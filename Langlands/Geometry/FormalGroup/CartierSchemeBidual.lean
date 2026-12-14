import Langlands.Geometry.FormalGroup.CartierPairingBidual
import Langlands.GroupScheme.Cartier.FiniteDualPairingExt

/-! # Cartier biduality on the affine coordinates of finite group schemes -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.AffineHopfMorphism GroupScheme.Cartier.FiniteDual
open CartierSeries
attribute [local instance] coordCocomm coordFinite
open private dualCoordIso bidualCoordinates from Langlands.Geometry.FormalGroup.CartierPairingBidual

variable {p : ℕ} {k : Type u} [Field k]
local notation "PG" => FinitePGroupScheme p k
local notation "R" => CommRingCat.of k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" T "]" => CommHopfAlgCat.of (CommRingCat.of k) (Dual k A[T])
local notation "I[" T "]" => hopfSpecIso (CommGroupScheme.toGrp (FinitePGroupScheme.G T))

private def δ (T : PG) : D[T.dual] ⟶ CommHopfAlgCat.of R (Dual k (Dual k A[T])) :=
  CommHopfAlgCat.ofHom (dualBialgHom (dualCoordIso p k T).hom.hom)

private def ε (T : PG) : CommHopfAlgCat.of R (Dual k (Dual k A[T])) ⟶ A[T] :=
  CommHopfAlgCat.ofHom (bidualEquiv k A[T]).symm.toBialgHom

/-- Evaluation from a finite group scheme into its actual double Cartier dual. -/
def schemeEvaluation (T : PG) : T.G ⟶ T.dual.dual.G :=
  Additive.ofMul ((I[T]).inv ≫ (hopfSpec R).map (ε T).op ≫ (hopfSpec R).map (δ T).op)

private theorem evaluation_coordinates (T : PG) :
    pullback (G := T.dual.dual.G.toGrp) (H := T.G.toGrp) (schemeEvaluation T).toMul =
      (dualCoordIso p k T.dual).inv ≫ δ T ≫ ε T := by
  have hi : (hopfSpec R).map (dualCoordIso p k T.dual).inv.op = (I[T.dual.dual]).inv :=
    hopfSpec.fullyFaithful.map_preimage _
  apply Quiver.Hom.op_inj
  apply hopfSpec.fullyFaithful.map_injective
  rw [pullback_map, op_comp, op_comp, Functor.map_comp, Functor.map_comp, hi]
  change (I[T]).hom ≫ ((I[T]).inv ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

variable [Fact p.Prime] [CharP k p] [PerfectRing k p]
attribute [local instance] coordinateCharP

theorem pullback_schemeEvaluation (T : PG) :
    pullbackCovector p k (G := T.G) (H := T.dual.dual.G) (schemeEvaluation T) =
      primitiveBidual p k T := by
  change DieudonneCovectors.map p k (pullback (G := T.dual.dual.G.toGrp) (H := T.G.toGrp)
    (schemeEvaluation T).toMul).hom = _
  rw [evaluation_coordinates]
  rfl

section Spectra
variable {Λ : CommRingCat.{u}} (A B : Type u) [CommRing A] [CommRing B] [HopfAlgebra Λ A] [HopfAlgebra Λ B]
  [Coalgebra.IsCocomm Λ A] [Coalgebra.IsCocomm Λ B] [Module.Finite Λ A] [Module.Finite Λ B]
  [Module.Projective Λ A] [Module.Projective Λ B]

set_option maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency true in
private theorem transpose (φ : Dual Λ A →ₐc[Λ] B) (S : Over (Spec Λ))
    (a : S ⟶ specOver Λ A) (b : S ⟶ specOver Λ B) :
    schemePairing Λ B S ((a ≫ specMap (bidualEquiv Λ A).symm.toAlgEquiv.toAlgHom) ≫
      specMap (dualBialgHom φ).toAlgHom) b = schemePairing Λ A S (b ≫ specMap φ.toAlgHom) a := by
  have h := schemePairing_dualMap («R» := Λ) (A := Dual Λ A) (B := B) φ S b
    (a ≫ specMap (bidualEquiv Λ A).symm.toAlgEquiv.toAlgHom)
  have h' := schemePairing_bidual Λ A S a (b ≫ specMap φ.toAlgHom)
  rw [← h]
  exact h'

end Spectra

set_option maxHeartbeats 500000 in
omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem schemeEvaluation_pairing (T : PG) (S : Over (Spec R)) (x : S ⟶ T.G.X) (y : S ⟶ T.dual.G.X) :
    finiteSchemePairing T.dual.G S (x ≫ (schemeEvaluation T).toMul.hom.hom) y =
      finiteSchemePairing T.G S y x := by
  let φ : Dual k A[T] →ₐc[k] A[T.dual] := (dualCoordIso p k T).hom.hom
  have hm : (hopfSpec R).map (dualCoordIso p k T).hom.op = (I[T.dual]).hom :=
    hopfSpec.fullyFaithful.map_preimage _
  have he : specMap φ.toAlgHom = (I[T.dual]).hom.hom.hom := congrArg (fun f => f.hom.hom) hm
  have hi : (I[T.dual]).inv.hom.hom ≫ (I[T.dual]).hom.hom.hom = 𝟙 T.dual.G.X :=
    congrArg (fun f => f.hom.hom) (I[T.dual]).inv_hom_id
  let a : S ⟶ specOver R A[T] := x ≫ (I[T]).inv.hom.hom
  let b : S ⟶ specOver R (Dual k (Dual k A[T])) := a ≫ specMap (bidualEquiv k A[T]).symm.toAlgEquiv.toAlgHom
  have hx : x ≫ (schemeEvaluation T).toMul.hom.hom = b ≫ specMap (dualBialgHom φ).toAlgHom := by
    dsimp only [b, a]
    simp only [Category.assoc]
    rfl
  have hy : (y ≫ (I[T.dual]).inv.hom.hom) ≫ specMap φ.toAlgHom = y := by
    rw [he, Category.assoc, hi, Category.comp_id]
  rw [finiteSchemePairing_apply, hx]
  refine (transpose (Λ := R) A[T] A[T.dual] φ S a (y ≫ (I[T.dual]).inv.hom.hom)).trans ?_
  rw [hy]
  rfl

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem schemeEvaluation_triangle (T : PG) :
    schemeEvaluation T.dual ≫ schemeDualMap (schemeEvaluation T) = 𝟙 T.dual.G := by
  apply GroupScheme.CommGroupScheme.hom_ext_points
  intro U z
  apply schemeDualPoint_ext_of_pairing T.G
  intro S a x
  change finiteSchemePairing T.G S (a ≫ z ≫ (schemeEvaluation T.dual).toMul.hom.hom ≫
    (schemeDualMap (schemeEvaluation T)).toMul.hom.hom) x =
      finiteSchemePairing T.G S (a ≫ z ≫ 𝟙 T.dual.G.X) x
  rw [← Category.assoc a, ← Category.assoc, ← finiteSchemePairing_dualMap,
    schemeEvaluation_pairing, schemeEvaluation_pairing, Category.comp_id]

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
theorem schemeEvaluation_natural (T U : PG) (f : T.G ⟶ U.G) :
    schemeEvaluation T ≫ schemeDualMap (G := U.dual.G) (H := T.dual.G) (schemeDualMap f) = f ≫ schemeEvaluation U := by
  apply GroupScheme.CommGroupScheme.hom_ext_points
  intro V z
  apply schemeDualPoint_ext_of_pairing U.dual.G
  intro S a y
  change finiteSchemePairing U.dual.G S (a ≫ z ≫ (schemeEvaluation T).toMul.hom.hom ≫
    (schemeDualMap (G := U.dual.G) (H := T.dual.G) (schemeDualMap f)).toMul.hom.hom) y =
      finiteSchemePairing U.dual.G S (a ≫ z ≫ f.toMul.hom.hom ≫ (schemeEvaluation U).toMul.hom.hom) y
  rw [← Category.assoc a, ← Category.assoc a, ← Category.assoc, ← Category.assoc,
    ← finiteSchemePairing_dualMap (G := U.dual.G) (H := T.dual.G) (schemeDualMap f), schemeEvaluation_pairing,
    schemeEvaluation_pairing, finiteSchemePairing_dualMap]
  rfl

end Langlands.DieudonneCovectors.CartierDual
