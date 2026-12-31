import Langlands.Stabilization.Local.WeightedPadic.RationalFixedApartment
import Langlands.Stabilization.Local.WeightedPadic.FixedApartmentRootsProof
import Langlands.GroupScheme.Rational.FixedSubtorusReflections

/-! # Restriction to the fixed cocharacter space -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GMFamily

universe u

namespace RationalFixedApartment

private theorem coordinates {n : ℕ} (s : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ (k : ℕ) (j : EuclideanSpace ℝ (Fin k) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      ∀ x, s x = x ↔ ∃ y, j y = x := by
  let H := LinearMap.ker (s.toLinearEquiv.toLinearMap - LinearMap.id)
  have hH (x) : x ∈ H ↔ s x = x := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    rfl
  let b := (stdOrthonormalBasis ℝ H).repr
  refine ⟨_, H.subtypeₗᵢ.comp b.symm.toLinearIsometry, fun x => ?_⟩
  rw [← hH]
  constructor
  · intro hx
    refine ⟨b ⟨x, hx⟩, ?_⟩
    exact congrArg Subtype.val (b.symm_apply_apply ⟨x, hx⟩)
  · rintro ⟨y, rfl⟩
    exact (b.symm y).property

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {θ : G ≅ G} {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {n : ℕ} (D : RationalApartmentMetric θ i n) (A : BasedApartmentAction θ i)

private theorem symmetry :
    ∃ s : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
      (∀ x, s (D.e x) = D.e (cocharacterRealCongr A.σ x)) ∧ (∀ r ∈ D.R, s r ∈ D.R) := by
  let c := cocharacterRealCongr A.σ
  let t := D.e.symm.trans (c.trans D.e)
  have ht (x y) : ⟪t x, t y⟫ = ⟪x, y⟫ := by
    simpa only [t, c, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using
      D.invariant A.σ θ (.inl rfl) A.g A.compat.symm (D.e.symm x) (D.e.symm y)
  let s := t.isometryOfInner ht
  have hs (x) : s (D.e x) = D.e (cocharacterRealCongr A.σ x) := by
    change D.e (c (D.e.symm (D.e x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨s, hs, fun r hr => ?_⟩
  obtain ⟨χ, hχ, he⟩ := (D.mem r).mp hr
  refine (D.mem _).mpr ⟨A.σ.inv ≫ χ,
    FixedSubtorusReflection.inv_comp_mem_relativeRoots (θ ≪≫ G.innerIso A.g) A.σ A.compat hχ, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := (cocharacterRealCongr A.σ).surjective y
  rw [← hs, s.inner_map_map, he, eval_eq_pair, eval_eq_pair, ← characterRealCongr_tmul,
    pair_congr]

private theorem vectors : ∃ r : characterLattice T → EuclideanSpace ℝ (Fin n),
    ∀ χ x, ⟪r χ, D.e x⟫ = eval T χ x := by
  let g (χ : characterLattice T) := ((eval T χ).comp D.e.symm.toLinearMap).toContinuousLinearMap
  refine ⟨fun χ => (InnerProductSpace.toDual ℝ _).symm (g χ), fun χ x => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  change eval T χ (D.e.symm (D.e x)) = _
  rw [LinearEquiv.symm_apply_apply]

end RationalFixedApartment

open RationalFixedApartment in
/-- Project each character vector by the adjoint of the isometric inclusion. -/
theorem rationalFixedApartment : RationalFixedApartmentStatement.{u} := by
  intro F _ G _ θ T i n D A
  obtain ⟨s, hs, hR⟩ := symmetry D A
  obtain ⟨k, j, hj⟩ := coordinates s
  obtain ⟨r, hr⟩ := vectors D
  let p := LinearMap.adjoint j.toLinearMap
  have hp (x y) : ⟪p x, y⟫ = ⟪x, j y⟫ := LinearMap.adjoint_inner_left j.toLinearMap y x
  have hmem (x) : x ∈ D.R ↔ ∃ χ ∈ relativeRoots i, r χ = x := by
    rw [D.mem]
    refine ⟨?_, ?_⟩
    · rintro ⟨χ, hχ, h⟩
      refine ⟨χ, hχ, ext_inner_right ℝ (fun y => ?_)⟩
      obtain ⟨v, rfl⟩ := D.e.surjective y
      rw [hr, h]
    · rintro ⟨χ, hχ, rfl⟩
      exact ⟨χ, hχ, hr χ⟩
  have hne (x) (hx : x ∈ D.R) : p x ≠ 0 := by
    obtain ⟨χ, hχ, rfl⟩ := (hmem x).mp hx
    obtain ⟨y, hy⟩ := (hj (D.e (1 ⊗ₜ[ℤ] A.ν))).mp (by rw [hs, cocharacterRealCongr_tmul, A.fixed])
    intro h
    have h0 := hp (r χ) y
    rw [h, inner_zero_left, hy, hr, eval_tmul, one_mul] at h0
    exact A.generic χ hχ (by exact_mod_cast h0.symm)
  let f := D.e.symm.toLinearMap.comp j.toLinearMap
  have hf (y) : D.e (f y) = j y := D.e.apply_symm_apply _
  let : DecidableEq (EuclideanSpace ℝ (Fin k)) := Classical.decEq _
  refine ⟨k, ⟨⟨f, D.e.symm.injective.comp j.injective, ?_, ?_, fun χ => p (r χ), ?_,
    D.R.image p, fixedApartmentRoots D.roots s hR j hj p hp hne, ?_⟩⟩⟩
  · intro x
    rw [← D.e.injective.eq_iff, ← hs, hj]
    exact exists_congr fun y => by rw [← D.e.injective.eq_iff (a := f y), hf]
  · intro x y
    rw [hf, hf, j.inner_map_map]
  · intro χ y
    rw [hp, ← hf, hr]
  · intro x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨χ, hχ, rfl⟩ := (hmem z).mp hz
      exact ⟨χ, hχ, rfl⟩
    · rintro ⟨χ, hχ, rfl⟩
      exact ⟨r χ, (hmem _).mpr ⟨χ, hχ, rfl⟩, rfl⟩

end Langlands.Stabilization.Local.WeightedPadic
