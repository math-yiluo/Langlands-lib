import Langlands.Stabilization.Geometric.Descent.GeometricTorus
import Langlands.Stabilization.Geometric.Descent.SemisimpleCentralizerProof
import Langlands.GroupScheme.Lie.IdentityComponentWeights
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # The common torus and the roots of the neutral point centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G C : GroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G) (t : rationalPoints T.toGrp)

section Lie

variable [IsAffineHom G.X.hom]

/-- A nonzero weight vector belongs to the Lie algebra of the point centralizer
 exactly when the weight takes the value one. -/
theorem weight_fixed {χ : characterLattice T} {v : Additive (lieKernel G k)}
    (hv : v ∈ weightSpace i χ) (hne : v ≠ 0) :
    v ∈ (G.pointCentralizer (rationalPoints.map i t)).lie k ↔
      Lie.characterValue (A := k) χ (toUnit _ ≫ t) = 1 := by
  let a := Lie.characterValue (A := k) χ (toUnit _ ≫ t)
  have hm : lieKernelMapLinear G (Algebra.ofId k k) v = v := by
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    have h : Algebra.ofId k k = AlgHom.id k k := Subsingleton.elim _ _
    rw [h, lieKernelMap_id]
  have hw := hv k (toUnit _ ≫ t)
  rw [hm, Category.assoc] at hw
  let y := rationalPoints.map i t
  have he : Lie.constant G (A := k) (toUnit _ ≫ y) = toUnit _ ≫ y := by
    rw [Lie.constant, Lie.affineMap_apply, ← Category.assoc]
    congr 1
    apply toUnit_unique
  have hfix : v ∈ (G.pointCentralizer y).lie k ↔ adjoint G k (toUnit _ ≫ y) v = v := by
    rw [SubgroupFunctor.mem_lie, mem_pointCentralizer]
    constructor
    · intro h
      apply Additive.toMul.injective
      apply Subtype.ext
      rw [adjoint_val, he, mul_inv_eq_iff_eq_mul]
      exact h.symm
    · intro h
      have hh := congrArg (fun z : Additive (lieKernel G k) => z.toMul.val) h
      dsimp only at hh
      rw [adjoint_val, he, mul_inv_eq_iff_eq_mul] at hh
      exact hh.symm
  change adjoint G k (toUnit _ ≫ y) v = (a : k) • v at hw
  rw [hfix, hw]
  constructor
  · intro h
    apply Units.ext
    exact smul_left_injective k hne (h.trans (one_smul k v).symm)
  · intro h
    change a = 1 at h
    rw [h, Units.val_one, one_smul]

/-- Compute roots for any representative of the full centralizer and any
 compatible torus factor. This uses the differential of the representative. -/
theorem roots_full [IsAffineHom C.X.hom] (c : C ⟶ G) (j : T.toGrp ⟶ C)
    (hc : (G.pointCentralizer (rationalPoints.map i t)).IsRepresentedBy c) (hj : j ≫ c = i) :
    roots j = {χ ∈ roots i | Lie.characterValue (A := k) χ (toUnit _ ≫ t) = 1} := by
  have : Mono c.hom.hom := hc.1
  ext χ
  constructor
  · intro hχ
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    have hw := lieKernelHomLinear_mem_weightSpace c j χ hv
    rw [hj] at hw
    have hn := (map_ne_zero_iff _ (Lie.targetMapLinear_injective c k)).mpr hne
    refine ⟨hj ▸ roots_subset_comp c j hχ, (weight_fixed i t hw hn).mp ?_⟩
    rw [SubgroupFunctor.lie_eq_range _ _ c hc]
    exact ⟨_, rfl⟩
  · rintro ⟨hχ, he⟩
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ.2
    have hm := (weight_fixed i t hv hne).mpr he
    rw [SubgroupFunctor.lie_eq_range _ _ c hc] at hm
    obtain ⟨w, rfl⟩ := hm
    rw [← hj] at hv
    have hw := (lieKernelHomLinear_mem_weightSpace_iff c j χ w).mp hv
    refine ⟨hχ.1, fun hb => hne ?_⟩
    rw [hb, Submodule.mem_bot] at hw
    rw [hw, map_zero]

end Lie

private theorem torus_point_semisimple (hT : IsTorus T.toGrp) :
    SemisimplePoint.IsSemisimple (rationalPoints.map i t) := by
  apply SemisimplePoint.map _ i
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  intro n ρ
  let f : CommAlgCat.of k k ⟶ CommAlgCat.of k (AlgebraicClosure k) :=
    CommAlgCat.ofHom (Algebra.ofId _ _)
  have h := SemisimplePoints.isSemisimple_of_isMultiplicativeType T.toGrp
    hT.isMultiplicativeType ρ ((algSpec _).map f.op ≫ rationalPointEquiv k T.toGrp.X t)
  rw [MatrixRepresentation.affineMatrix_naturality, ← rationalMatrix_eq_affineMatrix] at h
  let M := (ρ.rationalMatrix t : Matrix (Fin n) (Fin n) k)
  let e := Lie.coordinateTensorEquiv (k := k) (K := AlgebraicClosure k) n
  have he : Module.End.IsSemisimple (M.toLin'.baseChange (AlgebraicClosure k)) ↔
      Lie.IsGeometricallySemisimpleMatrix M :=
    e.isSemisimple_iff _ _ (LinearMap.ext fun v => Lie.coordinateTensorEquiv_baseChange M v)
  exact Algebra.isSemisimple_of_baseChange M.toLin' (he.mpr h)

variable [CharZero k] (hG : IsConnectedReductive G) (hs : IsSplitTorus T.toGrp)
local notation "y" => rationalPoints.map i t
local notation "Z" => fullCentralizer hG (y)

omit [CharZero k] in
private theorem containment : SubgroupFunctor.range i ≤ G.pointCentralizer (y) := by
  intro U b hb
  obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hb
  rw [mem_pointCentralizer, rationalPoints.map_apply, ← Category.assoc,
    ← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]

/-- The common split torus, factored through the canonical neutral centralizer. -/
def neutralTorus : T.toGrp ⟶ identityComponent (Z).group :=
  IdentityComponent.torusHom ((Z).represents.factorHom i (containment i t)) hs

theorem neutralTorus_comp : neutralTorus i t hG hs ≫ neutralι hG (y) = i := by
  rw [neutralTorus, neutralι, IdentityComponent.torusHom_comp_assoc]
  exact (Z).represents.factorHom_comp _ _

include hs in
theorem neutral_reductive : IsConnectedReductive (identityComponent (Z).group) :=
  (semisimpleCentralizer k G hG (y) (torus_point_semisimple i t hs.isTorus)).1

theorem neutralTorus_maximal (hi : IsMaximalTorus i) : IsMaximalTorus (neutralTorus i t hG hs) := by
  apply IsMaximalTorus.of_comp (neutralι_closed hG (y))
  rwa [neutralTorus_comp]

/-- On the neutral centralizer the root test is the same as for the full one. -/
theorem neutralTorus_roots [IsAffineHom G.X.hom] :
    roots (neutralTorus i t hG hs) =
      {χ ∈ roots i | Lie.characterValue (A := k) χ (toUnit _ ≫ t) = 1} := by
  rw [neutralTorus, IdentityComponent.roots_torusHom]
  exact roots_full i t (Z).hom _ (Z).represents ((Z).represents.factorHom_comp _ _)

end Langlands.Stabilization.Geometric.Descent.Parameter
