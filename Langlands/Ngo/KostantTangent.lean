import Langlands.Ngo.KostantTransverse
import Langlands.Ngo.RegularOrbit
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.GroupScheme.Lie.AdjointSliceExtension
import Langlands.GroupScheme.Lie.VectorSchemeProof

/-! # Lifting first-order displacements through the section orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Opposite
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Matrix

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 6144

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {K : Type u} [Field K] [Algebra k K]

open GeneralLinear.DualNumber in
private theorem first_order_mul {n K : Type*} [Field K] [Fintype n] (M : Matrix n n K)
    (x z : n → K) :
    let w : n → DualNumber K := fun i => TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (z i)
    w + epsilonMatrix M *ᵥ w = fun i =>
      TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr ((M *ᵥ x + z) i) := by
  funext i
  apply TrivSqZeroExt.ext <;>
    simp [Matrix.mulVec, dotProduct, epsilonMatrix, TrivSqZeroExt.fst_sum,
      TrivSqZeroExt.snd_sum, add_comm]

section Coordinates

private local instance : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom

variable [LocallyOfFiniteType G.X.hom]

private abbrev extend (x : Additive (lieKernel G K)) : Additive (lieKernel G (DualNumber K)) :=
  lieKernelMapLinear G (TrivSqZeroExt.inlAlgHom k K K) x

private abbrev jet (x z : Additive (lieKernel G K)) : Additive (lieKernel G (DualNumber K)) :=
  extend x + (TrivSqZeroExt.inr 1 : DualNumber K) • extend z

omit [LocallyOfFiniteType G.X.hom] in
private theorem coordinates_jet {d : ℕ} (c : FiniteCoordinates G d)
    (x z : Additive (lieKernel G K)) :
    coordinateEquiv c (DualNumber K) (jet x z) = fun i =>
      TrivSqZeroExt.inl (coordinateEquiv c K x i) + TrivSqZeroExt.inr (coordinateEquiv c K z i) := by
  have he (a : Additive (lieKernel G K)) : coordinateEquiv c (DualNumber K) (extend a) =
      fun i => TrivSqZeroExt.inl (coordinateEquiv c K a i) :=
    c.naturality (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K)) a
  rw [jet, map_add, map_smul, he, he]
  funext i
  apply TrivSqZeroExt.ext <;> simp

private theorem reduce_jet (x z : Additive (lieKernel G K)) :
    lieKernelMapLinear G (TrivSqZeroExt.fstHom k K K) (jet x z) = x := by
  let c := finiteCoordinates G
  apply (coordinateEquiv c K).injective
  have hf := c.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) (jet x z)
  refine hf.trans ?_
  change (fun i => (coordinateEquiv c (DualNumber K) (jet x z) i).fst) = _
  rw [coordinates_jet]
  simp

private theorem exists_jet (w : Additive (lieKernel G (DualNumber K))) :
    ∃ z, w = jet (lieKernelMapLinear G (TrivSqZeroExt.fstHom k K K) w) z := by
  let c := finiteCoordinates G
  refine ⟨(coordinateEquiv c K).symm (fun i => (coordinateEquiv c (DualNumber K) w i).snd), ?_⟩
  apply (coordinateEquiv c (DualNumber K)).injective
  rw [coordinates_jet, LinearEquiv.apply_symm_apply]
  have hf : coordinateEquiv c K (lieKernelMapLinear G (TrivSqZeroExt.fstHom k K K) w) =
      fun i => (coordinateEquiv c (DualNumber K) w i).fst :=
    c.naturality (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k K K)) w
  rw [hf]
  funext i
  apply TrivSqZeroExt.ext <;> simp

open GeneralLinear.DualNumber in
private theorem adjoint_jet (x y z : Additive (lieKernel G K)) :
    adjoint G (DualNumber K) y.toMul.val (jet x z) = jet x (⁅y, x⁆ + z) := by
  let c := finiteCoordinates G
  apply (coordinateEquiv c (DualNumber K)).injective
  rw [coordinates_jet, map_add (coordinateEquiv c K), ← adjointKernelDifferential_mulVec c K y x]
  unfold coordinateEquiv
  rw [← adjointRepresentation_affineAction, MatrixRepresentation.affineAction_apply,
    MatrixRepresentation.affineMatrix_lieKernel, matrixUnit_val, Matrix.add_mulVec,
    Matrix.one_mulVec, MatrixRepresentation.kernelDifferential_apply]
  have he := coordinates_jet c x z
  unfold coordinateEquiv at he
  rw [he]
  exact first_order_mul _ _ _

end Coordinates

private theorem jet_mem {x z : Additive (lieKernel G K)} (hx : InKostantSlice p x)
    (hz : z ∈ Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) ''
      (principalCentralizer p : Set _))) : InKostantSlice p (jet x z) := by
  let C := Submodule.span (DualNumber K) (lieKernelMapLinear G (Algebra.ofId k (DualNumber K)) ''
      (principalCentralizer p : Set _))
  have h (v : Additive (lieKernel G K)) (hv : v ∈ Submodule.span K
      (lieKernelMapLinear G (Algebra.ofId k K) '' (principalCentralizer p : Set _))) :
      extend v ∈ C := by
    unfold extend
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b, hb, rfl⟩ := ha
      rw [lieKernelMapLinear_base]
      exact Submodule.subset_span ⟨b, hb, rfl⟩
    | zero => rw [map_zero]; exact C.zero_mem
    | add a b _ _ ha hb => rw [map_add]; exact C.add_mem ha hb
    | smul r a _ ha => rw [LinearMap.map_smulₛₗ]; exact C.smul_mem _ ha
  have h' := h _ hx
  rw [extend, map_sub, lieKernelMapLinear_base] at h'
  unfold InKostantSlice jet
  rw [add_sub_right_comm]
  exact C.add_mem h' (C.smul_mem _ (h z hz))

variable {b : SchemeAction G (vectorScheme G)}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}

open Langlands.AlgebraicGeometry.TangentSmoothness

private theorem lift_at_one (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hε : IsKostantSection p χ ε)
    (a : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ toralBase k p.rootDatum)
    (t : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (DualNumber K))) ⟶ vectorScheme G)
    (ht : dualNumberReduction k K ≫ t = a ≫ ε) :
    ∃ (u : AffinePoints G (DualNumber K))
      (a' : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (DualNumber K))) ⟶
        toralBase k p.rootDatum), dualNumberReduction k K ≫ u = 1 ∧
      dualNumberReduction k K ≫ a' = a ∧ b.act u (a' ≫ ε) = t := by
  let := p.isConnectedReductive.smooth
  obtain ⟨w, rfl⟩ := (vectorPoints G (DualNumber K)).surjective t
  let x := lieKernelMapLinear G (TrivSqZeroExt.fstHom k K K) w
  have he (v : Additive (lieKernel G (DualNumber K))) :
      dualNumberReduction k K ≫ vectorPoints G (DualNumber K) v =
        vectorPoints G K (lieKernelMapLinear G (TrivSqZeroExt.fstHom k K K) v) :=
    (vectorPoints_naturality G (TrivSqZeroExt.fstHom k K K) v).symm
  rw [he] at ht
  have hx : InKostantSlice p x := by
    have := hε.mem a
    rw [← ht, Equiv.symm_apply_apply] at this
    exact this
  obtain ⟨v, hv⟩ := exists_jet w
  obtain ⟨y, z, hz, hv'⟩ := kostant_transverse p h hc hx v
  refine ⟨y.toMul.val, vectorPoints G (DualNumber K) (jet x z) ≫ χ, y.toMul.property, ?_, ?_⟩
  · rw [← Category.assoc, he, reduce_jet, show vectorPoints G K x = _ from ht,
      Category.assoc, hε.1, Category.comp_id]
  · rw [(hε.2 _ _).mp (jet_mem hx hz), hb, adjoint_jet, hv']
    exact congrArg (vectorPoints G _) hv.symm

/-- Lift arbitrary dual-number displacements at any translate of any section value. -/
theorem sectionOrbit_tangent (h : PrincipalGradingStatement.{u}) (hc : GoodCharacteristic k p.base)
    (hb : RepresentsAdjoint G b) (hε : IsKostantSection p χ ε)
    (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ G.X ⊗ toralBase k p.rootDatum) :
    IsTangentSurjectiveAtExtension (G.X ⊗ toralBase k p.rootDatum).hom (vectorScheme G).hom
      (sectionOrbit b ε).left x.left := by
  intro t ht ht'
  let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (DualNumber K)))
  let v : T ⟶ vectorScheme G := Over.homMk t ht
  let g := x ≫ fst G.X (toralBase k p.rootDatum)
  let a := x ≫ snd G.X (toralBase k p.rootDatum)
  let r := dualNumberReduction k K
  let s := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (TrivSqZeroExt.inlAlgHom k K K)).op
  have hrs : r ≫ s = 𝟙 _ := by
    exact Over.OverMorphism.ext (Langlands.AlgebraicGeometry.Picard.dualNumberAugmentation_comp_dualNumberProjection)
  have hv : r ≫ v = x ≫ sectionOrbit b ε := Over.OverMorphism.ext ht'
  rw [sectionOrbit, b.naturality, ← Category.assoc] at hv
  change r ≫ v = b.act g (a ≫ ε) at hv
  have hv' : r ≫ b.act (s ≫ g⁻¹) v = a ≫ ε := by
    rw [b.naturality, ← Category.assoc, hrs, Category.id_comp, hv, ← b.act_mul,
      inv_mul_cancel, b.act_one]
  obtain ⟨u, a', hu, ha', hact⟩ := lift_at_one h hc hb hε a _ hv'
  let y := lift ((s ≫ g) * u) a'
  refine ⟨y.left, Over.w y, ?_, ?_⟩
  · have hy : r ≫ y = x := by
      unfold y
      rw [comp_lift, MonObj.comp_mul, ← Category.assoc,
        hrs, Category.id_comp, hu, mul_one, ha']
      exact lift_comp_fst_snd x
    exact congrArg CommaMorphism.left hy
  · have hy : y ≫ sectionOrbit b ε = v := by
      unfold y
      rw [sectionOrbit, b.naturality, lift_fst, lift_snd_assoc, b.act_mul, hact,
        ← b.act_mul, ← MonObj.comp_mul, mul_inv_cancel, MonObj.comp_one, b.act_one]
    exact congrArg CommaMorphism.left hy

end Langlands.Ngo
