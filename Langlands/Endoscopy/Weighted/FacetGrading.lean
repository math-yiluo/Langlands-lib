import Langlands.Endoscopy.Weighted.FacetCompact
import Langlands.Endoscopy.Weighted.GradedNilpotentRaising

/-! # Realization of the common Lie grades in a reductive group over the residue field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GradedNilpotent
open scoped CategoryTheory.MonObj RationalLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v : ToralPoint D ℚ}

private theorem scalar_onGrade (τ : TameOperator k) (c : k) (d : ℚ) (z : AlgebraicClosure k) :
    τ.onGrade d (c • z) = c • τ.onGrade d z := by
  change τ.multiplier d * τ.gamma (c • z) = c • (τ.multiplier d * τ.gamma z)
  rw [map_smul, mul_smul_comm]

/-- The simultaneous descent equations are stable under residue scalars. -/
theorem Transport.smul_mem_grade (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)
    (c : k) (X : t.grade v d) : c • X.val ∈ t.grade v d := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := X.property
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    change c • X.val.1 = 0
    rw [h₁ h, smul_zero]
  · intro a h
    change c • X.val.2 a = 0
    rw [h₂ a h, smul_zero]
  · intro τ χ
    change c • X.val.1 (t.weight τ χ) = τ.onGrade d (c • X.val.1 χ)
    rw [h₃, scalar_onGrade]
  · intro τ a
    change c • X.val.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (c • X.val.2 a)
    rw [h₄, scalar_onGrade, mul_smul_comm]

namespace Residual

local notation "base" => Spec (CommRingCat.of k)

/-- One cyclic grading for all depths at a position, with the full fixed
    group acting on the graded pieces. -/
structure Grading (M : Residual t v) where
  G : GroupScheme base
  [affine : IsAffineHom G.X.hom]
  reductive : IsConnectedReductive G
  rank : splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤
    (Module.finrank ℤ D.X : ℕ∞)
  m : ℕ
  [nz : NeZero m]
  unit : (m : k) ≠ 0
  a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G
  C : GroupScheme base
  [smooth : Smooth C.X.hom]
  [affineC : IsAffineHom C.X.hom]
  j : C ⟶ G
  fixed : a.fixedSubgroup.IsRepresentedBy j
  closed : IsClosedSubgroup j
  groupEquiv : M.H ≃* rationalPoints C
  lie (d : ℚ) : t.grade v d →+ Additive (lieKernel G k)
  injective (d : ℚ) : Function.Injective (lie d)
  linear (d : ℚ) (c : k) (X : t.grade v d) :
    lie d ⟨c • X.val, t.smul_mem_grade v d c X⟩ = c • lie d X
  image (d : ℚ) (n : ℤ) : d * m = n → (lie d).range = (grade a (n : ZMod m)).toAddSubgroup
  support (d : ℚ) (X : t.grade v d) : X ≠ 0 → ∃ n : ℤ, d * m = n
  equivariant (d : ℚ) (g : M.H) (X : t.grade v d) :
    lie d (g • X) = rationalPoints.map j (groupEquiv g) • lie d X

attribute [instance] Grading.affine Grading.nz Grading.smooth Grading.affineC

namespace Grading

variable {M : Residual t v} (L : Grading M)

/-- Nilpotence in the ambient reductive Lie algebra, expressed by
    strictly positive cocharacter weights. -/
def Nilpotent (d : ℚ) (X : t.grade v d) : Prop :=
  ∃ ν : (Gm base).toGrp ⟶ L.G, L.lie d X ∈ Geometry.Building.cocharacterPositiveLie ν

/-- Map rational points of the identity component into the common group. -/
def connected : rationalPoints (identityComponent L.C) →* M.H :=
  L.groupEquiv.symm.toMonoidHom.comp (rationalPoints.map (identityComponentι L.C))

theorem mem_grade {d : ℚ} {n : ℤ} (h : d * L.m = n) (X : t.grade v d) :
    L.lie d X ∈ grade L.a (n : ZMod L.m) := by
  change L.lie d X ∈ (grade L.a (n : ZMod L.m)).toAddSubgroup
  rw [← L.image d n h]
  exact ⟨X, rfl⟩

theorem connected_smul (d : ℚ) (g : rationalPoints (identityComponent L.C)) (X : t.grade v d) :
    L.lie d (L.connected g • X) =
      rationalPoints.map (identityComponentι L.C ≫ L.j) g • L.lie d X := by
  rw [L.equivariant]
  change rationalPoints.map L.j (L.groupEquiv (L.groupEquiv.symm _)) • _ = _
  rw [MulEquiv.apply_symm_apply]
  rfl

end Grading
end Residual
end Langlands.Endoscopy.Weighted.Facet
