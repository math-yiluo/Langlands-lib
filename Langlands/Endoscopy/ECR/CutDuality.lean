import Batteries.Tactic.OpenPrivate
import Langlands.Endoscopy.ECR.BlockProjection
import Langlands.Representation.Aubert.AdjustedHomogeneousMultiplicativityProof
import Langlands.Representation.Aubert.LanglandsHeadDuality

/-! # Adjusted duality on a two-block Jacquet constituent -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear Aubert Aubert.SupportGrading Classification SmoothRep
open SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleGrothendieckProof
open SmoothRep.IrreducibleOperator VirtualRepresentation OrdinarySelection
open scoped Classical TensorProduct
universe v w

open private binaryAlternatingTensor supportSign_card from
  Langlands.Representation.Aubert.AdjustedHomogeneousMultiplicativityProof

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "D" => BlockShape.binary a b ha hb
local notation "t" => adjustedOperator E T

private theorem shape_eq : D = C := by
  unfold BlockShape.binary Shahidi.twoBlocks
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Change the block shape along an equality, retaining the Levi class. -/
def shapeMap {n : ℕ} {A B : BlockShape n} (h : A = B) : letI := T.topology
    A.FiniteLengthGrothendieckGroup.{w,v} E.Carrier →ₗ[ℤ]
      B.FiniteLengthGrothendieckGroup.{w,v} E.Carrier := by
  let := T.topology
  subst B
  exact LinearMap.id

private theorem shapeMap_class {n : ℕ} {A B : BlockShape n} (h : A = B) : letI := T.topology
    ∀ (X : ∀ i, SmoothRep.{0,v,max v w} ℂ (GeneralLinear (A.size i) E.Carrier))
      (Y : ∀ i, SmoothRep.{0,v,max v w} ℂ (GeneralLinear (B.size i) E.Carrier)), HEq X Y →
    ∀ hX hY, shapeMap T h (ofRepresentation (FiniteTensor.externalSmoothObject X) hX) =
      ofRepresentation (FiniteTensor.externalSmoothObject Y) hY := by
  let := T.topology
  subst B
  intro X Y he hX hY
  cases he
  rfl

private theorem shapeMap_alternating {n : ℕ} {A B : BlockShape n} (h : A = B) : letI := T.topology
    ∀ x, alternatingOperatorOnLevi.{v,w} E T B (shapeMap T h x) =
      shapeMap T h (alternatingOperatorOnLevi E T A x) := by
  let := T.topology
  subst B
  intro x
  rfl

/-- The exterior tensor of virtual classes in the coordinates of `Shahidi.twoBlocks`. -/
def cutTensor : letI := T.topology
    (GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} a E.Carrier ⊗[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} b E.Carrier) →ₗ[ℤ]
        (C).FiniteLengthGrothendieckGroup.{w,v} E.Carrier :=
  letI := T.topology
  (shapeMap T (shape_eq ha hb)).comp (productLeviTensorMap E T ha hb
    (productLeviTensorPrerequisites.{v,w} E T ha hb))

local notation "c" => cutTensor T ha hb
local notation "A₀" => alternatingOperatorOnLevi E T C

theorem cutTensor_class : letI := T.topology
    ∀ (X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier))
      (Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)) hX hY hW,
    c (ofRepresentation X hX ⊗ₜ[ℤ] ofRepresentation Y hY) =
      ofRepresentation (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)) hW := by
  let := T.topology
  intro X Y hX hY hW
  refine (congrArg (shapeMap T (shape_eq ha hb))
    (productLeviTensorMap_classes E T ha hb
      (productLeviTensorPrerequisites.{v,w} E T ha hb) ⟨X,hX⟩ ⟨Y,hY⟩)).trans ?_
  apply shapeMap_class T (shape_eq ha hb) ((T.binaryPairFamilyFunctor ha hb).obj (X,Y))
    (twoBlockFactors ha hb X Y)
  apply Function.hfunext rfl
  intro i j hij
  cases hij
  fin_cases i <;> rfl

theorem cutTensor_alternating : letI := T.topology
    ∀ x y, (A₀) (cutTensor.{v,w} T ha hb (x ⊗ₜ[ℤ] y)) =
      c (alternatingOperator E T a x ⊗ₜ[ℤ] alternatingOperator E T b y) := by
  let := T.topology
  intro x y
  exact (shapeMap_alternating T (shape_eq ha hb) _).trans
    (congrArg (shapeMap T (shape_eq ha hb)) (binaryAlternatingTensor E T ha hb x y))

theorem CutPair.sign : letI := T.topology
    ∀ {Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)}
      {X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier)}
      {Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)},
      CutPair T ha hb Z X Y → ∀ (hZ : Z.IsIrreducible) (hX : X.IsIrreducible) (hY : Y.IsIrreducible),
      supportSign E T (a+b) (irreducibleIsoClass Z hZ) =
        supportSign E T a (irreducibleIsoClass X hX) * supportSign E T b (irreducibleIsoClass Y hY) := by
  let := T.topology
  intro Z X Y h hZ hX hY
  obtain ⟨hx,hx'⟩ := supportSign_card E T X hX _ (isSupercuspidalSupport_supercuspidalSupport' X hX)
  obtain ⟨hy,hy'⟩ := supportSign_card E T Y hY _ (isSupercuspidalSupport_supercuspidalSupport' Y hY)
  obtain ⟨_,hz⟩ := supportSign_card E T Z hZ _ (isSupercuspidalSupport_supercuspidalSupport' Z hZ)
  rw [hz,hx',hy',h.support T ha hb hZ hX hY, Multiset.card_add, ← pow_add]
  congr 1
  omega

/-- The ambient support sign converts the unadjusted alternating sum on a
Jacquet constituent into the tensor of the two adjusted classes. -/
theorem CutPair.adjusted : letI := T.topology
    ∀ {Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)}
      {X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier)}
      {Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)},
      CutPair T ha hb Z X Y → ∀ (hZ : Z.IsIrreducible), X.IsIrreducible → Y.IsIrreducible →
      ∀ hX hY hW, supportSign E T (a+b) (irreducibleIsoClass Z hZ) •
        A₀ (ofRepresentation (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y)) hW) =
        c (t a (ofRepresentation X hX) ⊗ₜ[ℤ] t b (ofRepresentation Y hY)) := by
  let := T.topology
  intro Z X Y h hZ hx hy hX hY hW
  rw [← cutTensor_class T ha hb X Y hX hY hW,cutTensor_alternating,h.sign T ha hb hZ hx hy]
  have ex := adjustedOperator_irreducible E T a X hx
  have ey := adjustedOperator_irreducible E T b Y hy
  unfold finiteLengthClass at ex ey
  rw [ex,ey,TensorProduct.smul_tmul_smul,map_smul]

set_option maxHeartbeats 550000 in
/-- The adjusted involution preserves the actual supercuspidal support of
an irreducible representation of positive rank. -/
theorem adjusted_same_support {n : ℕ} (hn : 0 < n) : letI := T.topology
    ∀ X : Simple.{v,max v w} (GeneralLinear n E.Carrier),
    ∃ Y : Simple.{v,max v w} (GeneralLinear n E.Carrier),
      t n (simpleClass X) = simpleClass Y ∧
      (T.supercuspidalSupport X.obj : Multiset T.CuspidalDatum.{max v w,v}) =
        T.supercuspidalSupport Y.obj := by
  let := T.topology
  intro X
  obtain ⟨Y,hY,he⟩ := LanglandsHeadDuality.adjustedOperator_irreducible_eq E T n X.obj X.property.1
  refine ⟨⟨Y,hY,(finiteLengthAdmissibility E T).1 n Y (hasFiniteLength_of_isIrreducible hY)⟩,he,?_⟩
  by_contra hnq
  let : Fintype (BlockShape n) := Fintype.ofFinite _
  let f : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} n E.Carrier →ₗ[ℤ] ℤ :=
    (Finsupp.lapply (irreducibleIsoClass Y hY)).comp factorMap
  have h1 : f (GeneralLinear.finiteLengthClass n E.Carrier Y (hasFiniteLength_of_isIrreducible hY)) = 1 := by
    simp [f,finiteLengthClass,factorMap_ofRepresentation,compositionFactors_irreducible Y hY,generator]
  rw [← he,adjustedOperator_irreducible E T n X.obj X.property.1,alternatingOperator_finiteLengthClass,map_smul,map_sum] at h1
  have hz (B : BlockShape n) : f (GeneralLinear.finiteLengthClass n E.Carrier _
      (normalizedInductionJacquet_hasFiniteLength E T X.obj
        (hasFiniteLength_of_isIrreducible X.property.1) B)) = 0 := by
    unfold f
    rw [finiteLengthClass,LinearMap.comp_apply,Finsupp.lapply_apply,
      factorMap_ofRepresentation]
    by_contra hne
    have hs := (mem_support_compositionFactors_iff_isSubquotient _ Y hY).mp
      (Finsupp.mem_support_iff.mpr hne)
    exact hnq (support_induce_jacquet T hn B X.obj Y X.property.1 hY hs)
  simp only [map_smul,hz,smul_zero,Finset.sum_const_zero,zero_ne_one] at h1

end Langlands.Endoscopy.ECR.SymmetricBlocks
