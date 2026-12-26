import Langlands.Stabilization.Spectral.FiniteRankSeparation
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simultaneous trace interpolation by Jacobson density -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

universe uA uM uI

variable {A : Type uA} [Ring A] [Algebra ℂ A]

/-- The commutant acts by scalars when one algebra element acts nontrivially
with finite rank. -/
private theorem scalar_of_finiteAction {M : Type uM} [AddCommGroup M] [Module ℂ M]
    [Module A M] [IsScalarTower ℂ A M] [IsSimpleModule A M]
    (hb : ∃ b : A, DistribSMul.toLinearMap ℂ M b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ M b ∈ finiteRankEnd M) (T : Module.End A M) :
    ∃ c : ℂ, ∀ v : M, T v = c • v := by
  obtain ⟨b, hne, hfin⟩ := hb
  let B := DistribSMul.toLinearMap ℂ M b
  let S := B.range
  have : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr (mt LinearMap.range_eq_bot.mp hne)
  have : FiniteDimensional ℂ S := (mem_finiteRankEnd_iff B).mp hfin
  let T' := T.restrictScalars ℂ
  have hS : ∀ x ∈ S, T' x ∈ S := by
    rintro _ ⟨y, rfl⟩
    exact ⟨T y, (T.map_smul b y).symm⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (T'.restrict hS)
  obtain ⟨w, hw⟩ := hc.exists_hasEigenvector
  have hw0 : w.val ≠ 0 := fun h => hw.2 (Subtype.ext h)
  have he : T w.val = c • w.val := congrArg Subtype.val hw.apply_eq_smul
  refine ⟨c, fun v => ?_⟩
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hw0 v
  change a • w.val = v at ha
  rw [← ha, T.map_smul, he]
  exact (DistribSMul.toLinearMap ℂ M a).map_smul c w.val

variable {ι : Type uI} [Fintype ι] (M : ι → Type uM) [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, Module A (M i)] [∀ i, IsScalarTower ℂ A (M i)]
  [∀ i, IsSimpleModule A (M i)]

/-- Realize the prescribed maps on the images of the `B i`. -/
private theorem density_on_images
    (hne : Pairwise (fun i j => ¬ Nonempty (M i ≃ₗ[A] M j)))
    (hb : ∀ i, ∃ b : A, DistribSMul.toLinearMap ℂ (M i) b ≠ 0 ∧
      DistribSMul.toLinearMap ℂ (M i) b ∈ finiteRankEnd (M i))
    (B : ∀ i, finiteRankEnd (M i)) (P : ∀ i, Module.End ℂ (M i)) :
    ∃ a : A, ∀ i, ∀ v : M i, a • (B i).val v = P i ((B i).val v) := by
  classical
  have hdiag (φ : Module.End A (∀ i, M i)) (i : ι) :
      ∃ c : ℂ, ∀ x : ∀ k, M k, φ x i = c • x i := by
    let f (k : ι) : M k →ₗ[A] M i := (LinearMap.proj i).comp (φ.comp (LinearMap.single A M k))
    obtain ⟨c, hc⟩ := scalar_of_finiteAction (hb i) (f i)
    refine ⟨c, fun x => ?_⟩
    calc
      φ x i = ∑ k, φ (Pi.single k (x k)) i := by
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum, Finset.sum_apply]
      _ = φ (Pi.single i (x i)) i := by
        apply Finset.sum_eq_single i
        · intro k _ hki
          have h : f k = 0 := (f k).bijective_or_eq_zero.resolve_left fun hbij =>
            hne hki ⟨LinearEquiv.ofBijective (f k) hbij⟩
          exact LinearMap.congr_fun h (x k)
        · simp
      _ = c • x i := hc (x i)
  let p : Module.End (Module.End A (∀ i, M i)) (∀ i, M i) :=
    { toFun := fun x i => P i (x i)
      map_add' := fun x y => funext fun i => (P i).map_add (x i) (y i)
      map_smul' := fun φ x => by
        funext i
        obtain ⟨c, hc⟩ := hdiag φ i
        change P i (φ x i) = φ (fun k => P k (x k)) i
        rw [hc, hc, map_smul] }
  let b := fun i => Module.finBasis ℂ (B i).val.range
  let s : Finset (∀ i, M i) := Finset.univ.biUnion fun i =>
    Finset.univ.image fun k => Pi.single i ((b i k).val)
  obtain ⟨a, ha⟩ := jacobson_density p s
  refine ⟨a, fun i v => ?_⟩
  let u := (B i).val.range.subtype
  have he : (DistribSMul.toLinearMap ℂ (M i) a).comp u = (P i).comp u := by
    apply (b i).ext
    intro k
    have hk : Pi.single i (b i k).val ∈ s :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
    have h := congrArg (fun x => x i) (ha _ hk)
    change P i (Pi.single i (b i k).val i) = a • Pi.single i (b i k).val i at h
    rw [Pi.single_eq_same] at h
    exact h.symm
  exact LinearMap.congr_fun he ((B i).val.rangeRestrict v)

/-- One algebra element gives all the requested trace values. -/
theorem finiteRankSeparation : FiniteRankSeparationStatement.{uA, uM, uI} := by
  classical
  intro A _ _ ι _ M _ _ _ _ _ hne hb B hB c
  have hv : ∀ i, ∃ v, (B i).val v ≠ 0 := by
    intro i
    by_contra! h
    exact hB i (Subtype.ext (LinearMap.ext h))
  choose v hv using hv
  choose ℓ hℓ using fun i => Module.Projective.exists_dual_eq_one ℂ (hv i)
  let P : ∀ i, Module.End ℂ (M i) := fun i => (ℓ i).smulRight (c i • v i)
  obtain ⟨a, ha⟩ := density_on_images M hne hb B P
  refine ⟨a, fun i => ?_⟩
  unfold translatedTrace
  have h : (⟨(DistribSMul.toLinearMap ℂ (M i) a).comp (B i).val,
      (B i).property.comp_left (DistribSMul.toLinearMap ℂ (M i) a)⟩ : finiteRankEnd (M i)) =
      FiniteRankEnd.rankOne ((ℓ i).comp (B i).val) (c i • v i) :=
    Subtype.ext (LinearMap.ext (ha i))
  rw [h, FiniteRankEnd.trace_rankOne, map_smul, LinearMap.comp_apply, hℓ, smul_eq_mul, mul_one]

end Langlands.Stabilization.Spectral
