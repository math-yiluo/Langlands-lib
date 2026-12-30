import Langlands.Covering.KazhdanPatterson.KPPrimaryPowerFiber
import Langlands.Covering.KazhdanPatterson.KPTraceGeometricSum
import Batteries.Tactic.OpenPrivate

/-! # Summing regular elliptic classes over powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands _root_.Polynomial Filter
open GeneralLinear (scalar)
open scoped Classical IntermediateField
open private classFiber_eq from Langlands.Covering.KazhdanPatterson.KPRegularPowerFiber
open private pow_root_scalar_mul from Langlands.Covering.KazhdanPatterson.KPTraceEllipticPower

variable {K : Type} [Field K] {r n : ℕ} {c : ℤ}
local notation "G" => GeneralLinear r K
local notation "D" => ConjClasses (GeneralLinear r K)

/-- Rational conjugacy classes with a regular elliptic representative. -/
def IsKPEllipticClass (d : ConjClasses (GeneralLinear r K)) : Prop :=
  ∃ x : GeneralLinear r K, IsRegularElliptic x ∧ ConjClasses.mk x = d

theorem isKPEllipticClass_mk (x : G) :
    IsKPEllipticClass (ConjClasses.mk x) ↔ IsRegularElliptic x := by
  refine ⟨?_, fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,he⟩
  obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp he.symm)
  have h := isRegularElliptic_conj_iff u⁻¹ x
  rw [inv_inv,hu] at h
  exact h.mp hy

private theorem primary_of_elliptic {x : G} (hx : IsRegularElliptic x) : KPPrimary x :=
  KPPrimary.of_dvd_pow hx.2 (k := 1) (by rw [pow_one])

variable [CharZero K] [NeZero n] (hr : 0 < r) (hζ : (primitiveRoots n K).Nonempty)
  (h1 : KPMezoAssumptionOne n r c)
include hr hζ h1

/-- Under the rank coprimality condition a regular elliptic matrix generates
exactly the same field as its power. Thus its power is again regular elliptic. -/
theorem kpElliptic_power_iff (x : G) : IsRegularElliptic (x ^ n) ↔ IsRegularElliptic x := by
  refine ⟨kpTrace_elliptic_of_power x, fun hx => ?_⟩
  let p := x.val.charpoly
  have : Fact (Irreducible p) := ⟨hx.2⟩
  let E := AdjoinRoot p
  have : FiniteDimensional K E := (AdjoinRoot.powerBasis hx.2.ne_zero).finite
  let e := charpolyRootEvaluation x.val
  have hi := (regularMatrixCentralizerAlgebra K r x.val hx.1).2.2.1
  let y : E := AdjoinRoot.root p ^ n
  have hy : e y = (x ^ n).val := by
    unfold y p
    rw [map_pow, show e (AdjoinRoot.root x.val.charpoly) = x.val from charpolyRootEvaluation_root _,
      Units.val_pow_eq_pow_val]
  have hint : IsIntegral K y := Algebra.IsIntegral.isIntegral y
  have hdvd : minpoly K y ∣ (x ^ n).val.charpoly := by
    apply minpoly.dvd
    apply hi
    change e _ = e 0
    rw [← aeval_algHom_apply, hy, Matrix.aeval_self_charpoly, map_zero]
  have hm := (primary_of_elliptic hx).mem_power_adjoin hr hζ h1
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
  obtain ⟨q,hq⟩ := hm
  let b : K⟮y⟯ := ⟨y, IntermediateField.mem_adjoin_simple_self K y⟩
  let j := (e.comp (IntermediateField.val K⟮y⟯))
  have hj : j (aeval b q) = x.val := by
    rw [← aeval_algHom_apply, show j b = (x ^ n).val from hy]
    exact hq
  have he : x.val.charpoly = minpoly K (aeval b q) := by
    apply minpoly.eq_of_irreducible_of_monic hx.2 _ (Matrix.charpoly_monic _)
    apply hi.comp (show Function.Injective (IntermediateField.val K⟮y⟯) from Subtype.val_injective)
    change j _ = j 0
    rw [← aeval_algHom_apply, hj, Matrix.aeval_self_charpoly, map_zero]
  let := IntermediateField.adjoin.finiteDimensional hint
  have hdeg := minpoly.natDegree_le (A := K) (aeval b q)
  rw [← he, IntermediateField.adjoin.finrank hint, Matrix.charpoly_natDegree_eq_dim] at hdeg
  have heq := eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (Matrix.charpoly_monic _) hdvd (by rwa [Matrix.charpoly_natDegree_eq_dim])
  have hir : Irreducible (x ^ n).val.charpoly := heq ▸ minpoly.irreducible hint
  exact ⟨hir.separable,hir⟩

/-- If each elliptic nonpower eventually gives zero upstairs, matching a sum
of orbital terms over scalar translates suffices for the whole elliptic part.
The threshold may depend on the class. -/
theorem kpEventually_sum_elliptic {ι : Type*} {l : Filter ι}
    (S T : Finset D) (f g : ι → D → ℂ)
    (hf : ∀ i d, d ∉ S → f i d = 0) (hg : ∀ i d, d ∉ T → g i d = 0)
    (hb : ∀ y : G, IsRegularElliptic y → (¬ ∃ x : G, x ^ n = y) →
      ∀ᶠ i in l, g i (ConjClasses.mk y) = 0)
    (hm : ∀ x : G, IsRegularElliptic x → ∀ᶠ i in l,
      ∑' a : rootsOfUnity n K, f i (ConjClasses.mk (scalar a.val * x)) =
        g i (ConjClasses.mk (x ^ n))) :
    ∀ᶠ i in l, (∑ d ∈ S with IsKPEllipticClass d, f i d) =
      ∑ d ∈ T with IsKPEllipticClass d, g i d := by
  let F (i : ι) (d : D) := if IsKPEllipticClass d then f i d else 0
  let H (i : ι) (d : D) := if IsKPEllipticClass d then g i d else 0
  let P := kpClassPower (r := r) (F := K) n
  have hF (i : ι) (x : G) (hx : F i (ConjClasses.mk x) ≠ 0) : KPPrimary x := by
    apply primary_of_elliptic
    by_contra h
    exact hx (ite_eq_right (mt (isKPEllipticClass_mk x).mp h))
  have hsub (d : D) : ∀ᶠ i in l, ∑' z : P ⁻¹' {d}, F i z.val = H i d := by
    obtain ⟨y,rfl⟩ := ConjClasses.exists_rep d
    by_cases hy : IsRegularElliptic y
    · by_cases hp : ∃ x : G, x ^ n = y
      · obtain ⟨x,rfl⟩ := hp
        have hx := (kpElliptic_power_iff hr hζ h1 x).mp hy
        filter_upwards [hm x hx] with i hi
        unfold P
        rw [classFiber_eq]
        refine ((primary_of_elliptic hx).tsum_powerClass hr hζ h1 _ (hF i)).trans ?_
        refine (tsum_congr fun a => ?_).trans (hi.trans (ite_eq_left ((isKPEllipticClass_mk _).mpr hy)).symm)
        apply ite_eq_left
        rw [isKPEllipticClass_mk, ← kpElliptic_power_iff hr hζ h1, pow_root_scalar_mul]
        exact hy
      filter_upwards [hb y hy hp] with i hi
      rw [show H i (ConjClasses.mk y) = 0 by simp [H,hi]]
      refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
      rintro ⟨d,hd⟩
      obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
      obtain ⟨u,hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (show ConjClasses.mk (x ^ n) = ConjClasses.mk y from hd))
      exact (hp ⟨u * x * u⁻¹, by rw [conj_pow,hu]⟩).elim
    refine Eventually.of_forall fun i => ?_
    rw [show H i (ConjClasses.mk y) = 0 from ite_eq_right (mt (isKPEllipticClass_mk y).mp hy)]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    rintro ⟨d,hd⟩
    obtain ⟨x,rfl⟩ := ConjClasses.exists_rep d
    apply ite_eq_right
    intro hx
    exact hy ((isKPEllipticClass_mk y).mp ⟨x ^ n,
      (kpElliptic_power_iff hr hζ h1 x).mpr ((isKPEllipticClass_mk x).mp hx),hd⟩)
  filter_upwards [(eventually_all_finset (S.image P ∪ T)).mpr (fun d _ => hsub d)] with i hi
  have hs : HasSum (F i) (∑ d ∈ S, F i d) := hasSum_sum_of_ne_finset_zero (f := F i) (s := S)
    (fun d hd => by simp [F,hf i d hd])
  have ht : HasSum (H i) (∑ d ∈ T, H i d) := hasSum_sum_of_ne_finset_zero (f := H i) (s := T)
    (fun d hd => by simp [H,hg i d hd])
  rw [Finset.sum_filter, Finset.sum_filter]
  refine HasSum.unique ((hs.tsum_fiberwise P).congr_fun ?_) ht
  intro d
  by_cases hd : d ∈ S.image P ∪ T
  · exact (hi d hd).symm
  have ht' : d ∉ T := fun h => hd (Finset.mem_union_right _ h)
  rw [show H i d = 0 by simp [H,hg i d ht']]
  symm
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro z
  have hz : z.val ∉ S := fun h => hd (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,h,z.property⟩))
  simp [F,hf i _ hz]

end Langlands.KazhdanPatterson
