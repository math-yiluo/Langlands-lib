import Langlands.GroupScheme.Lie.CharZeroCentralTorus
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Nilpotent.BaseChangeReflection
import Langlands.GroupScheme.Rational.ReductiveSolvableTorus
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.BaseChangeReflection

/-! # Connected reductive groups with abelian Lie algebra in characteristic zero

Over a field of characteristic zero, a connected reductive group whose tangent Lie algebra is
abelian is a torus. Over an algebraic closure every tangent vector then has the whole Lie
algebra as tangent centralizer, so the group is nilpotent; nilpotence descends, and a solvable
connected reductive group is a torus.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]

namespace Lie

set_option maxRecDepth 3000 in
/-- A tangent vector which commutes with `X` lies in the tangent Lie algebra of the adjoint
centralizer of `X`. -/
theorem mem_elementCentralizerLie_of_lie_eq_zero (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (X Y : Additive (lieKernel G k))
    (h : ⁅X, Y⁆ = 0) : Y ∈ elementCentralizerLie G X.toMul := by
  let c := finiteCoordinates G
  apply (mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mpr
  let e := c.equiv (.of (CommRingCat.of k) k)
  have hbr : adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    adjointDifferentialLieHom_apply_bracket c X Y
  change adjointDifferentialFamily c X (e Y) = 0
  rw [hbr, h]
  exact e.map_zero

/-- If the tangent Lie algebra of `G` over `k` is abelian, so is its tangent Lie algebra with
coefficients in any `k`-algebra. -/
theorem lie_eq_zero_of_scalarExtension (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (A : Type u) [CommRing A] [Algebra k A]
    (hab : ∀ X Y : Additive (lieKernel G k), ⁅X, Y⁆ = 0) (X Y : Additive (lieKernel G A)) :
    ⁅X, Y⁆ = 0 := by
  obtain ⟨x, rfl⟩ := (kernelScalarExtensionLieEquiv G A).surjective X
  obtain ⟨y, rfl⟩ := (kernelScalarExtensionLieEquiv G A).surjective Y
  have hxy : ⁅x, y⁆ = 0 := by
    induction x using TensorProduct.inductionOn with
    | tmul a x =>
      induction y using TensorProduct.inductionOn with
      | tmul b y => rw [LieAlgebra.ExtendScalars.bracket_tmul, hab, TensorProduct.tmul_zero]
      | add y y' h h' =>
        refine (lie_add (a ⊗ₜ[k] x) y y').trans ?_
        rw [h, h', add_zero]
    | add x x' h h' =>
      refine (add_lie x x' y).trans ?_
      rw [h, h', add_zero]
  refine ((kernelScalarExtensionLieEquiv G A).toLieHom.map_lie x y).symm.trans ?_
  rw [hxy]
  exact (kernelScalarExtensionLieEquiv G A).toLieHom.map_zero

end Lie

set_option synthInstance.maxHeartbeats 200000 in
set_option maxRecDepth 3000 in
/-- **Connected reductive groups with abelian Lie algebra are tori.** Over a field of
characteristic zero, a connected reductive group whose tangent Lie algebra is abelian is a
torus. -/
theorem IsConnectedReductive.isTorus_of_lie_eq_zero [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (hab : ∀ X Y : Additive (lieKernel G k), ⁅X, Y⁆ = 0) :
    IsTorus G := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let K := AlgebraicClosure k
  let b := algebraBaseMap k K
  have hb := fieldExtension_fpqc (k := k) (K := K)
  let : Flat b := hb.2.1
  let : Surjective b := hb.1
  let Gb := (GroupScheme.baseChange b).obj G
  let : IsAffineHom Gb.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
  let : LocallyOfFiniteType Gb.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
  let : Smooth Gb.X.hom := inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom b))
  let : ConnectedSpace Gb.X.left := G.connectedSpace_baseChange_of_smooth_affine b
  have habK : ∀ X Y : Additive (lieKernel G K), ⁅X, Y⁆ = 0 :=
    Lie.lie_eq_zero_of_scalarExtension G K hab
  have habb : ∀ X Y : Additive (lieKernel Gb K), ⁅X, Y⁆ = 0 := by
    intro X Y
    apply (Lie.kernelBaseChangeLieEquiv k K G).injective
    rw [LieHom.map_lie, habK]
    exact ((Lie.kernelBaseChangeLieEquiv k K G).toLieHom.map_zero).symm
  have hnil : IsNilpotentGroupScheme Gb :=
    isNilpotentGroupScheme_of_semisimpleCentralizers_eq_top_of_charZero (k := K) fun X _ =>
      eq_top_iff.mpr fun Y _ =>
        Lie.mem_elementCentralizerLie_of_lie_eq_zero Gb (Additive.ofMul X) Y (habb _ _)
  exact hG.isTorus_of_isSolvableGroupScheme
    (IsNilpotentGroupScheme.of_baseChange b hnil).isSolvableGroupScheme

end Langlands.GroupScheme
