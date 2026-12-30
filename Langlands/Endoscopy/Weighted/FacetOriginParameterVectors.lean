import Langlands.Endoscopy.Weighted.FacetOriginParameterLevel

/-! # Integral chart vectors fixed at a tame level -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet.OriginFibre

open Langlands.GroupScheme LocalGalois.Separable Ngo Nonstandard
open scoped GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k} {t : Transport R k}
  {v : ToralPoint D ℚ} {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)}
  {a : GeometricLie.Points (SeparableClosure F) C.G}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "pt" => GeometricLie.Points K C.G
local notation "V" => Additive (lieKernel C.G K)
local notation "e" => sectionsEquiv C.G

namespace ParameterLevel

variable {σ : Gal(SeparableClosure F/F)}

theorem Fixed.smul_expand (hC : C.Realizes t) (hf : Fixed t C h a σ)
    (Y : ToralPoint D K) (z : R → K) :
    σ • C.expand (Y,z) = C.expand (changePoint 1 (galoisValues σ) Y, fun b => σ (z b)) := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  rw [C.expand_split, coefficient_smul_add, hC.tangent τ σ hτ, hf.wt τ hτ,
    C.expand_split (changePoint _ _ _) (fun b => σ (z b)), C.expand_zero_left, C.expand_zero_left,
    coefficient_smul_sum]
  simp only [coefficient_smul_smul, hf.root]

theorem Fixed.shift (hC : C.Realizes t) (hf : Fixed t C h a σ) (X : V) :
    adjoint C.G K (σ • C.point h) X = adjoint C.G K (C.point h) X := by
  obtain ⟨Y, rfl⟩ : ∃ Y, σ • Y = X := ⟨σ⁻¹ • X, smul_inv_smul σ X⟩
  have hn : σ • adjoint C.G K (C.point h) Y = adjoint C.G K (σ • C.point h) (σ • Y) :=
    adjoint_naturality C.G σ.toAlgHom _ _
  rw [← hn]
  obtain ⟨⟨Y,z⟩, rfl⟩ := C.expand.surjective Y
  rw [C.adjoint_point_expand, hf.smul_expand hC, hf.smul_expand hC, C.adjoint_point_expand]
  simp only [map_mul, hf.val]

theorem Fixed.ad_move (hC : C.Realizes t) (hf : Fixed t C h a σ) (p : pt) (X : V) :
    adjoint C.G K (move C h a (σ • p)) X = adjoint C.G K (σ • move C h a p) X := by
  have hEq : adjoint C.G K (σ • C.point h) = adjoint C.G K (C.point h) :=
    LinearMap.ext (hf.shift hC)
  have hinv : adjoint C.G K (σ • C.point h)⁻¹ = adjoint C.G K (C.point h)⁻¹ := by
    apply LinearMap.ext
    intro Y
    have he (g : pt) (Z : V) : adjoint C.G K g⁻¹ (adjoint C.G K g Z) = Z := by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
    have hy : adjoint C.G K (C.point h) (adjoint C.G K (C.point h)⁻¹ Y) = Y := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
    exact (congrArg (adjoint C.G K (σ • C.point h)⁻¹) hy.symm).trans (by
      rw [← hEq, he])
  simp only [move, smul_mul', smul_inv', hf.point, map_mul, hEq, hinv]

theorem integral_coords (X : V) : C.splitBound 0 0 X ↔
    (∀ χ, (C.expand.symm X).1 χ ∈ O) ∧ ∀ b, (C.expand.symm X).2 b ∈ O := by
  simp only [mem_sepClosureIntegers_iff_addValuation]
  simp [Chart.splitBound, rootDepth]

private theorem reduces_add {x y : K} (hx : B.ReducesTo x 0) (hy : B.ReducesTo y 0) :
    B.ReducesTo (x + y) 0 := by
  obtain ⟨hx, hx'⟩ := hx
  obtain ⟨hy, hy'⟩ := hy
  refine ⟨add_mem hx hy, ?_⟩
  change B.integerResidue (⟨x, hx⟩ + ⟨y, hy⟩) = 0
  rw [map_add, hx', hy', add_zero]

private theorem reduces_sum {I : Type*} (u : Finset I) (g : I → K)
    (hg : ∀ j, B.ReducesTo (g j) 0) : B.ReducesTo (∑ j ∈ u, g j) 0 := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨zero_mem _, map_zero B.integerResidue⟩
  | @insert j u hj hu =>
    rw [Finset.sum_insert hj]
    exact reduces_add (hg j) hu

private theorem reduces_smul (L : V →ₗ[K] K) {c : K} (hc : c ∈ O) {Y : V}
    (hY : B.ReducesTo (L Y) 0) : B.ReducesTo (c • L Y) 0 := by
  have hr : B.ReducesTo c (B.integerResidue ⟨c, hc⟩) := ⟨hc, rfl⟩
  simpa only [mul_zero, smul_eq_mul] using OriginCoords.reduces_mul hr hY

/-- Test a linear functional on integral vectors fixed throughout the level.
The duals of an integral weight basis and the chart root vectors suffice. -/
theorem test_fixed (hC : C.Realizes t) {H : Subgroup Gal(K/F)}
    (hf : ∀ σ ∈ H, Fixed t C h a σ) (L : V →ₗ[K] K)
    (htest : ∀ Y, C.splitBound 0 0 Y → (∀ σ ∈ H, σ • Y = Y) → B.ReducesTo (L Y) 0)
    (Y : V) (hY : C.splitBound 0 0 Y) : B.ReducesTo (L Y) 0 := by
  classical
  let b := Module.finBasis ℤ D.X
  let d (i : Fin (Module.finrank ℤ D.X)) : ToralPoint D K :=
    (Int.castRingHom K).toAddMonoidHom.toIntLinearMap.comp (b.coord i)
  have hd (i : Fin (Module.finrank ℤ D.X)) (χ : D.X) : d i χ = (b.repr χ i : K) := rfl
  obtain ⟨⟨Z,z⟩, rfl⟩ := C.expand.surjective Y
  rw [integral_coords, LinearEquiv.symm_apply_apply] at hY
  have hZ : C.expand (Z, 0) = ∑ i, Z (b i) • C.expand (d i, 0) := by
    simp only [← map_smul, ← map_sum]
    apply congrArg C.expand
    apply Prod.ext
    · apply b.ext
      intro j
      simp [Prod.fst_sum, LinearMap.sum_apply, hd, Module.Basis.repr_self, Finsupp.single_apply]
    · simp [Prod.snd_sum]
  rw [C.expand_split, hZ, C.expand_zero_left, map_add, map_sum, map_sum]
  apply reduces_add
  · apply reduces_sum
    intro i
    rw [map_smul]
    apply reduces_smul L (hY.1 (b i))
    apply htest
    · rw [integral_coords, LinearEquiv.symm_apply_apply]
      exact ⟨fun χ => by rw [hd]; exact intCast_mem _ _, fun _ => zero_mem _⟩
    · intro σ hσ
      rw [(hf σ hσ).smul_expand hC]
      have he : changePoint 1 (galoisValues σ) (d i) = d i := by
        apply LinearMap.ext
        intro χ
        change σ (d i χ) = d i χ
        rw [hd, map_intCast]
      simp [he]
      rfl
  · apply reduces_sum
    intro j
    rw [map_smul]
    apply reduces_smul L (hY.2 j)
    refine htest _ ?_ (fun σ hσ => (hf σ hσ).root j)
    rw [integral_coords, Denominator.expand_symm_root]
    refine ⟨fun _ => zero_mem _, fun i => ?_⟩
    simp only [Pi.single_apply]
    split <;> first | exact one_mem _ | exact zero_mem _

end ParameterLevel
end Langlands.Endoscopy.Weighted.Facet.OriginFibre
