import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Group.LeftQuotientInversion
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentOrderProof
import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagOrbit
import Mathlib.RingTheory.Idempotents

/-! # Compactness of the quotient by a kernel flag stabilizer -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set Filter Finset _root_.Topology

universe u v

section Idempotents

variable {A : Type v} [Ring A] {m : ℕ} {e f : Fin m → A}

private theorem sum_mul_idempotent (he : OrthogonalIdempotents e) (f : Fin m → A) (i : Fin m) :
    (∑ j, f j * e j) * e i = f i * e i := by
  simp only [Finset.sum_mul, mul_assoc, he.mul_eq, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private theorem idempotent_mul_sum (he : OrthogonalIdempotents e) (f : Fin m → A) (i : Fin m) :
    e i * (∑ j, e j * f j) = e i * f i := by
  simp only [Finset.mul_sum, ← mul_assoc, he.mul_eq, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

variable [TopologicalSpace A] [IsTopologicalRing A]

private theorem isClosed_completeOrthogonalIdempotents [T2Space A] :
    IsClosed {f : Fin m → A | CompleteOrthogonalIdempotents f} := by
  have hs : {f : Fin m → A | CompleteOrthogonalIdempotents f} =
      (⋂ i, ⋂ j, {f : Fin m → A | f i * f j = if i = j then f i else 0}) ∩
        {f : Fin m → A | ∑ i, f i = 1} := by
    ext f
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, completeOrthogonalIdempotents_iff,
      OrthogonalIdempotents.iff_mul_eq]
  rw [hs]
  refine (isClosed_iInter fun i => isClosed_iInter fun j => ?_).inter
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  exact isClosed_eq ((continuous_apply i).mul (continuous_apply j))
    (by by_cases h : i = j <;> simp [h, continuous_apply, continuous_const])

private theorem conjugation_eq_of_sum_mul (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) {a : Aˣ} (ha : (a : A) = ∑ j, f j * e j) (i : Fin m) :
    conjugationHomeomorph a (e i) = f i := by
  rw [conjugationHomeomorph_apply, eq_comm, a.eq_mul_inv_iff_mul_eq, ha,
    sum_mul_idempotent he, idempotent_mul_sum hf]

private theorem compact_representatives_idempotents [T2Space A] [LocallyCompactSpace Aˣ]
    (hVal : IsOpenEmbedding (Units.val : Aˣ → A)) {R : Set A} (hR : IsCompact R) (e : Fin m → A) :
    ∃ C : Set Aˣ, IsCompact C ∧ ∀ b : Fin m → A, (∀ i, b i ∈ R) →
      CompleteOrthogonalIdempotents b → (∃ g : Aˣ, ∀ i, conjugationHomeomorph g⁻¹ (e i) = b i) →
      ∃ c ∈ C, ∀ i, conjugationHomeomorph c⁻¹ (e i) = b i := by
  classical
  let S := (Set.univ.pi fun _ : Fin m => R) ∩ {f | CompleteOrthogonalIdempotents f}
  have hS : IsCompact S := (isCompact_univ_pi fun _ : Fin m => hR).inter_right
    isClosed_completeOrthogonalIdempotents
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : Aˣ)
  have hKv : (Units.val : Aˣ → A) '' K ∈ 𝓝 (1 : A) :=
    hVal.image_mem_nhds.mpr hKn
  let U (f : Fin m → A) := (fun b : Fin m → A => ∑ i, b i * f i) ⁻¹' (Units.val '' K)
  have hU (f : Fin m → A) (hf : f ∈ S) : U f ∈ 𝓝 f := by
    have hcont : Continuous (fun b : Fin m → A => ∑ i, b i * f i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
    have hsum : (∑ i, f i * f i) = 1 := by
      simp only [fun i => (hf.2.idem i).eq, hf.2.complete]
    exact hcont.continuousAt.preimage_mem_nhds (hsum ▸ hKv)
  -- Close families are conjugate by a unit in the fixed compact neighbourhood.
  obtain ⟨I, hI, hCover⟩ := hS.elim_nhds_subcover U hU
  have hLift (f : Fin m → A) : ∃ r : Aˣ,
      (∃ g : Aˣ, ∀ i, conjugationHomeomorph g⁻¹ (e i) = f i) →
        ∀ i, conjugationHomeomorph r⁻¹ (e i) = f i := by
    by_cases h : ∃ g : Aˣ, ∀ i, conjugationHomeomorph g⁻¹ (e i) = f i
    · obtain ⟨g, hg⟩ := h
      exact ⟨g, fun _ => hg⟩
    · exact ⟨1, fun hf => (h hf).elim⟩
  choose r hr using hLift
  let C (f : Fin m → A) := (fun u : Aˣ => r f * u⁻¹) '' K
  refine ⟨⋃ f ∈ I, C f, I.isCompact_biUnion (fun f _ =>
    hK.image (continuous_const.mul continuous_inv)), ?_⟩
  rintro b hbR hb ⟨g, hg⟩
  have hbS : b ∈ S := ⟨fun i _ => hbR i, hb⟩
  obtain ⟨f, hfI, hbU⟩ := mem_iUnion₂.mp (hCover hbS)
  obtain ⟨a, haK, ha⟩ := (show (∑ i, b i * f i) ∈ Units.val '' K from hbU)
  have hfb (i : Fin m) : conjugationHomeomorph a (f i) = b i :=
    conjugation_eq_of_sum_mul (hI f hfI).2.toOrthogonalIdempotents hb.toOrthogonalIdempotents ha i
  have hfOrbit : ∃ u : Aˣ, ∀ i, conjugationHomeomorph u⁻¹ (e i) = f i := by
    refine ⟨g * a, fun i => ?_⟩
    rw [mul_inv_rev, conjugationHomeomorph_mul, hg i, ← hfb i, ← conjugationHomeomorph_mul,
      inv_mul_cancel, conjugationHomeomorph_one]
  refine ⟨r f * a⁻¹, mem_iUnion₂.mpr ⟨f, hfI, a, haK, rfl⟩, fun i => ?_⟩
  rw [mul_inv_rev, inv_inv, conjugationHomeomorph_mul, hr f hfOrbit i, hfb i]

end Idempotents

section Flags

variable {A : Type v} [Ring A] {x : A} {m : ℕ} {e f : ℕ → A}

private theorem completeOrthogonalIdempotents_of_split (h : IsKernelFlagSplitting x m e) :
    CompleteOrthogonalIdempotents (fun i : Fin m => e i) where
  idem i := h.idem i
  ortho := fun _ _ hij => h.orth _ _ (fun heq => hij (Fin.ext heq))
  complete := by rw [Fin.sum_univ_eq_sum_range]; exact h.sum_eq_one

private theorem split_eq_zero_of_le (h : IsKernelFlagSplitting x m e) {i : ℕ} (hi : m ≤ i) :
    e i = 0 := by
  simpa only [h.sum_eq_one, mul_one] using mul_sum_range_of_le h.orth hi

private theorem idempotent_sandwich_of_same_flag (he : IsKernelFlagSplitting x m e)
    (hf : IsKernelFlagSplitting x m f) (i : ℕ) : e i * f i * e i = e i := by
  let p (k : ℕ) := ∑ j ∈ range k, e j
  let q (k : ℕ) := ∑ j ∈ range k, f j
  have hqi : IsIdempotentElem (q i) :=
    (show OrthogonalIdempotents f from ⟨hf.idem, fun _ _ h => hf.orth _ _ h⟩).isIdempotentElem_sum
  have hqp : q i * p i = q i := (he.flag i _).mp ((hf.flag i _).mpr hqi.eq)
  have hqe : q i * e i = 0 := by
    rw [← hqp, mul_assoc, show p i * e i = 0 from sum_range_mul_of_le he.orth le_rfl, mul_zero]
  have heq : e i * (q i + f i) = e i := by
    simpa only [q, Finset.sum_range_succ] using (hf.flag (i + 1) _).mp (he.mul_pow_succ_eq_zero i)
  calc
    e i * f i * e i = (e i * (q i + f i)) * e i := by
      rw [mul_add, add_mul, mul_assoc (e i) (q i), hqe, mul_zero, zero_add]
    _ = e i := by rw [heq, he.idem]

variable [TopologicalSpace A] [IsTopologicalRing A]

private theorem mul_conjugation_inv_eq_iff (g : Aˣ) (v a b : A) :
    v * conjugationHomeomorph g⁻¹ a = b ↔ (v * ((g⁻¹ : Aˣ) : A)) * a = b * ((g⁻¹ : Aˣ) : A) := by
  rw [← g⁻¹.mul_left_inj]
  simp only [conjugationHomeomorph_apply, inv_inv, mul_assoc, Units.mul_inv, mul_one]

private theorem conjugation_pow (g : Aˣ) (x : A) (k : ℕ) :
    conjugationHomeomorph g x ^ k = conjugationHomeomorph g (x ^ k) :=
  (map_pow (MulSemiringAction.toRingHom _ A (ConjAct.toConjAct g)) x k).symm

private theorem split_conjugation (h : IsKernelFlagSplitting x m e) (g : Aˣ) :
    IsKernelFlagSplitting (conjugationHomeomorph g⁻¹ x) m
      (fun i => conjugationHomeomorph g⁻¹ (e i)) := by
  let φ := MulSemiringAction.toRingHom _ A (ConjAct.toConjAct g⁻¹)
  change IsKernelFlagSplitting (φ x) m (fun i => φ (e i))
  refine ⟨fun i => by rw [← map_mul, h.idem], fun i j hij => by rw [← map_mul, h.orth i j hij, map_zero],
    by rw [← map_sum, h.sum_eq_one, map_one], fun k v => ?_⟩
  rw [← map_pow, ← map_sum]
  change v * conjugationHomeomorph g⁻¹ (x ^ k) = 0 ↔
    v * conjugationHomeomorph g⁻¹ (∑ i ∈ range k, e i) = v
  rw [mul_conjugation_inv_eq_iff, zero_mul, mul_conjugation_inv_eq_iff, h.flag]

private theorem exists_conjugation_of_same_flag (he : IsKernelFlagSplitting x m e)
    (hf : IsKernelFlagSplitting x m f) : ∃ a : Aˣ, ∀ i : Fin m, conjugationHomeomorph a (e i) = f i := by
  let a : Fin m → A := fun i => e i
  let b : Fin m → A := fun i => f i
  have ha : CompleteOrthogonalIdempotents a := completeOrthogonalIdempotents_of_split he
  have hb : CompleteOrthogonalIdempotents b := completeOrthogonalIdempotents_of_split hf
  have hProd {c d : Fin m → A} (hc : CompleteOrthogonalIdempotents c)
      (hd : OrthogonalIdempotents d) (h : ∀ i, c i * d i * c i = c i) :
      (∑ i, c i * d i) * (∑ i, d i * c i) = 1 := by
    rw [Finset.mul_sum, ← hc.complete]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, sum_mul_idempotent hd, h]
  let u : Aˣ :=
    { val := ∑ i, b i * a i
      inv := ∑ i, a i * b i
      val_inv := hProd hb ha.toOrthogonalIdempotents (fun i => idempotent_sandwich_of_same_flag hf he i)
      inv_val := hProd ha hb.toOrthogonalIdempotents (fun i => idempotent_sandwich_of_same_flag he hf i) }
  exact ⟨u, fun i => conjugation_eq_of_sum_mul ha.toOrthogonalIdempotents hb.toOrthogonalIdempotents rfl i⟩

end Flags

/-- Over a nonarchimedean local field, the quotient of the ambient unit group by the
stabilizer of a nilpotent kernel flag is compact. -/
theorem compactSpace_kernelFlagQuotient (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]
    {x : A} {m : ℕ} (hx : x ^ m = 0) :
    CompactSpace (Langlands.Induction.LeftQuotient (kernelFlagUnitGroup F x)) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  obtain ⟨R, hR, _, _, hRidem⟩ := semisimpleIdempotentOrder F A
  obtain ⟨e, _, he⟩ := exists_isKernelFlagSplitting R hRidem hx
  obtain ⟨C, hC, hCover⟩ := compact_representatives_idempotents hVal hR (fun i : Fin m => e i)
  apply Langlands.Induction.compactSpace_leftQuotient_of_compact_representatives _ hC
  intro g
  let y := conjugationHomeomorph g⁻¹ x
  have hy : y ^ m = 0 := by
    change conjugationHomeomorph g⁻¹ x ^ m = 0
    rw [conjugation_pow, hx]
    simp
  obtain ⟨f, hfR, hf⟩ := exists_isKernelFlagSplitting R hRidem hy
  obtain ⟨a, ha⟩ := exists_conjugation_of_same_flag (split_conjugation he g) hf
  obtain ⟨c, hc, hcf⟩ := hCover (fun i => f i) (fun i => hfR i)
    (completeOrthogonalIdempotents_of_split hf) ⟨g * a⁻¹, fun i => by
      rw [mul_inv_rev, inv_inv, conjugationHomeomorph_mul]
      exact ha i⟩
  have hcf' (i : ℕ) : conjugationHomeomorph c⁻¹ (e i) = f i := by
    by_cases hi : i < m
    · exact hcf ⟨i, hi⟩
    · rw [split_eq_zero_of_le he (Nat.le_of_not_gt hi), split_eq_zero_of_le hf (Nat.le_of_not_gt hi)]
      simp
  have hFlags (k : ℕ) (v : A) :
      (v * ((g⁻¹ : Aˣ) : A)) * x ^ k = 0 ↔ (v * ((c⁻¹ : Aˣ) : A)) * x ^ k = 0 := by
    have hz (u : Aˣ) : v * conjugationHomeomorph u⁻¹ x ^ k = 0 ↔
        (v * ((u⁻¹ : Aˣ) : A)) * x ^ k = 0 := by
      rw [conjugation_pow, mul_conjugation_inv_eq_iff, zero_mul]
    rw [← hz g, ← hz c, hf.flag, (split_conjugation he c).flag]
    simp only [hcf']
  refine ⟨g * c⁻¹, (mem_kernelFlagUnitGroup_iff F).mpr (fun k v => ?_), c, hc, ?_⟩
  · simpa only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left] using hFlags k (v * (g : A))
  · rw [mul_assoc, inv_mul_cancel, mul_one]

/-- The quotient by the unit group preserving the kernel flag of a nilpotent element is compact. -/
def KernelFlagQuotientCompactStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] (x : A),
    IsNilpotent x → CompactSpace (Langlands.Induction.LeftQuotient (kernelFlagUnitGroup F x))

theorem kernelFlagQuotientCompact : KernelFlagQuotientCompactStatement.{u, v} := by
  intro F _ _ _ _ A _ _ _ _ _ _ _ x ⟨m, hm⟩
  exact compactSpace_kernelFlagQuotient F hm

end Langlands.HarmonicAnalysis.UnitConjugation
