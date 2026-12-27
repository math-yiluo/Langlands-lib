import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.SubgroupLieIdeal

/-! # The Cartan subalgebra of a regular chart

For a point `x` of the Lie algebra of `G` over a field `F` and a chart `X : RegularChart x`,
the tangent map of the torus `X.i : T ⟶ G` identifies the Lie algebra of `T` with the
centralizer `Cartan G x = ker (ad x)` (`RegularChart.cartanEquiv`). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.Endoscopy.LieKernel
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.LieTrace

variable {F : Type u} [Field F]

set_option maxRecDepth 3000 in
/-- A tangent vector in the tangent centralizer of `X` commutes with `X`. -/
theorem lie_eq_zero_of_mem_elementCentralizerLie (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (X Y : Additive (lieKernel G F))
    (h : Y ∈ Lie.elementCentralizerLie G X.toMul) : ⁅X, Y⁆ = 0 := by
  let c := Lie.finiteCoordinates G
  have h' := (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp h
  let e := c.equiv (.of (CommRingCat.of F) F)
  have hbr : Lie.adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    Lie.adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [← hbr, LinearEquiv.map_zero]
  exact h'

/-- The centralizer of `x` is the tangent centralizer of `x`. -/
theorem mem_cartan_iff_mem_elementCentralizerLie (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x v : Space G) :
    v ∈ Cartan G x ↔ v ∈ Lie.elementCentralizerLie G x.toMul := by
  rw [Cartan, LinearMap.mem_ker, LieModule.toEnd_apply_apply]
  exact ⟨fun h => Lie.mem_elementCentralizerLie_of_lie_eq_zero G x v h,
    fun h => lie_eq_zero_of_mem_elementCentralizerLie G x v h⟩

/-- The torus of a chart is affine. -/
theorem RegularChart.isAffineHom {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {x : Space G} (X : RegularChart x) : IsAffineHom X.T.toGrp.X.hom :=
  X.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom

/-- A vector centralizes `x` exactly when it is tangent to the torus of a chart of `x`. -/
theorem RegularChart.mem_cartan_iff {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {x : Space G} (X : RegularChart x)
    (v : Space G) : v ∈ Cartan G x ↔ ∃ t, Lie.targetMap X.i F t = v.toMul := by
  have := X.isAffineHom
  rw [mem_cartan_iff_mem_elementCentralizerLie, Lie.elementCentralizerLie,
    (Lie.elementCentralizer G x.toMul).lie_eq_range F X.i X.represents]
  exact ⟨fun ⟨t, ht⟩ => ⟨t.toMul, congrArg Additive.toMul ht⟩,
    fun ⟨t, ht⟩ => ⟨Additive.ofMul t, congrArg Additive.ofMul ht⟩⟩

/-- The linear equivalence between the Lie algebra of the torus of a chart and the centralizer. -/
def RegularChart.cartanEquiv {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {x : Space G} (X : RegularChart x) [IsAffineHom X.T.toGrp.X.hom] :
    Additive (lieKernel X.T.toGrp F) ≃ₗ[F] Cartan G x :=
  haveI : Mono X.i.hom.hom := X.represents.1
  LinearEquiv.ofBijective
    ((Lie.targetMapLinear X.i F).codRestrict (Cartan G x)
      fun t => (X.mem_cartan_iff _).mpr ⟨t.toMul, rfl⟩)
    ⟨fun s t h => Lie.targetMapLinear_injective X.i F (congrArg Subtype.val h),
      fun v => by
        obtain ⟨t, ht⟩ := (X.mem_cartan_iff v.val).mp v.property
        exact ⟨Additive.ofMul t, Subtype.ext (congrArg Additive.ofMul ht)⟩⟩

theorem RegularChart.cartanEquiv_apply {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {x : Space G} (X : RegularChart x)
    [IsAffineHom X.T.toGrp.X.hom] (t : Additive (lieKernel X.T.toGrp F)) :
    (X.cartanEquiv t).val = Lie.targetMapLinear X.i F t := rfl

/-- The isomorphism of group schemes underlying an isomorphism of commutative group schemes. -/
def torusGroupIso {T T' : CommGroupScheme (Spec (CommRingCat.of F))} (a : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom a.hom
  inv := CommGroupScheme.groupHom a.inv
  hom_inv_id := congrArg CommGroupScheme.groupHom a.hom_inv_id
  inv_hom_id := congrArg CommGroupScheme.groupHom a.inv_hom_id

/-- An isomorphism of the tori of two charts induces an identification of the centralizers. -/
theorem RegularChart.exists_induces {G S : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType S.X.hom] {x : Space G} {z : Space S} (X : RegularChart x)
    (Z : RegularChart z) (a : X.T ≅ Z.T) :
    ∃ e : Cartan G x ≃ₗ[F] Cartan S z, X.Induces Z a e := by
  have := X.isAffineHom
  have := Z.isAffineHom
  refine ⟨(X.cartanEquiv.symm.trans (Lie.targetEquiv (torusGroupIso a) F)).trans Z.cartanEquiv,
    fun v => ⟨(X.cartanEquiv.symm v).toMul, ?_, rfl⟩⟩
  have h := congrArg Subtype.val (X.cartanEquiv.apply_symm_apply v)
  rw [RegularChart.cartanEquiv_apply] at h
  exact congrArg Additive.toMul h

end Langlands.Endoscopy.LieTrace
