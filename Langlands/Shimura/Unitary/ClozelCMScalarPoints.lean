import Langlands.Algebra.ConjugateNormBaseChange
import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.Global.AdelicWeilTopology
import Langlands.Global.NumberFieldAdeleTensorNorm
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.Global.HeckeCharacter
import Langlands.Global.AdelicFunctoriality.IdeleClassNorm
import Langlands.Global.Arithmetic.HarrisNormTwistInfinityProof
import Langlands.Global.HeckeCharacterUnramifiedNorm
import Langlands.Shimura.Unitary.HarrisScalarLocalNorm
import Langlands.ClassFieldTheory.Global.CompletionTower
import Langlands.GroupScheme.MultiplicativeGeometry
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Imaginary quadratic scalar points of the Harris similitude group -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj NumberField.LiesOver
  Langlands.Global.AdelicFunctoriality.InfiniteExtension

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme
open Langlands.Algebra (tensorConjugation conjugateNorm algebraMap_conjugateNorm)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (L : Type) [Field L] [NumberField L] [IsTotallyComplex L] [IsQuadraticExtension ℚ L]
  [Algebra L F]

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

private theorem cmConjugation_fixed_is_rational (x : L) (hx : cmConjugation ℚ L x = x) :
    ∃ a : ℚ, algebraMap ℚ L a = x := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
  have hcard : Nat.card (L ≃ₐ[ℚ] L) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, IsQuadraticExtension.finrank_eq_two]
  obtain ⟨g, -, hg⟩ := (Nat.card_eq_two_iff' (1 : L ≃ₐ[ℚ] L)).mp hcard
  intro σ
  by_cases hσ : σ = 1
  · rw [hσ]
    rfl
  · rw [(hg σ hσ).trans (hg _ (cmConjugation_ne_one ℚ L)).symm]
    exact hx

private def cmScalarHom : L →ₐ[ℚ] A :=
  ((algebraMap F A).comp (algebraMap L F)).toRatAlgHom

private theorem cmScalarHom_conjugation (x : L) :
    D.rationalInvolution (cmScalarHom (F := F) (A := A) L x) =
      cmScalarHom (F := F) (A := A) L (cmConjugation ℚ L x) := by
  let φ : F →+* ℂ := Classical.choice inferInstance
  change D.involution (algebraMap F A (algebraMap L F x)) =
    algebraMap F A (algebraMap L F (cmConjugation ℚ L x))
  rw [D.onCenter]
  apply congrArg (algebraMap F A)
  apply φ.injective
  rw [embedding_cmConjugation E F φ]
  exact (embedding_cmConjugation ℚ L (φ.comp (algebraMap L F)) x).symm

variable (B : CommAlgCat ℚ)

private def cmScalarTensorHom : B ⊗[ℚ] L →ₐ[B] B ⊗[ℚ] A :=
  Algebra.TensorProduct.map (AlgHom.id B B) (cmScalarHom (F := F) L)

private theorem cmScalarTensorHom_naturality {B' : CommAlgCat ℚ} (a : B ⟶ B')
    (z : B ⊗[ℚ] L) :
    AlgebraInvolution.changeCoefficients (A := A) a.hom (cmScalarTensorHom (F := F) L B z) =
      cmScalarTensorHom (F := F) L B' (Algebra.TensorProduct.map a.hom (AlgHom.id ℚ L) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem cmScalarTensorHom_conjugation (z : B ⊗[ℚ] L) :
    D.rationalInvolution.baseChange B (cmScalarTensorHom (F := F) (A := A) L B z) =
      cmScalarTensorHom (F := F) (A := A) L B (tensorConjugation (cmConjugation ℚ L) B z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    change (D.rationalInvolution.baseChange B)
      (b ⊗ₜ[ℚ] (cmScalarHom (F := F) (A := A) L x)) =
      b ⊗ₜ[ℚ] (cmScalarHom (F := F) (A := A) L (cmConjugation ℚ L x))
    rw [AlgebraInvolution.baseChange_tmul, D.cmScalarHom_conjugation L x]
  | add z w hz hw => simp only [map_add, AlgebraInvolution.apply_add, hz, hw]

private theorem cmScalarTensorHom_commute (z : B ⊗[ℚ] L) (a : B ⊗[ℚ] A) :
    Commute (cmScalarTensorHom (F := F) (A := A) L B z) a := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | add z w hz hw => rw [map_add]; exact hz.add_left hw
  | tmul b x =>
    change Commute (b ⊗ₜ[ℚ] (algebraMap F A (algebraMap L F x))) a
    induction a using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | add a a' ha ha' => exact ha.add_right ha'
    | tmul b' y =>
      change (b ⊗ₜ[ℚ] (algebraMap F A (algebraMap L F x))) * (b' ⊗ₜ[ℚ] y) =
        (b' ⊗ₜ[ℚ] y) * (b ⊗ₜ[ℚ] (algebraMap F A (algebraMap L F x)))
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_comm b b', Algebra.commutes]

local notation "σ" => D.rationalInvolution
local notation "NL" => conjugateNorm (cmConjugation ℚ L) (cmConjugation_involutive ℚ L)
  (cmConjugation_fixed_is_rational L)

/-- Imaginary quadratic scalar units give actual similitudes over any rational coefficient algebra.
Their multiplier is the product with the quadratic conjugate. -/
def clozelCMScalarSimilitudes : (B ⊗[ℚ] L)ˣ →* ((σ).baseChange B).similitudes := by
  let j := cmScalarTensorHom (F := F) (A := A) L B
  let f := (Units.map j.toMonoidHom).prod (Units.map (NL B))
  apply f.codRestrict
  intro z
  rw [((σ).baseChange B).mem_similitudes_iff]
  change j z.val * ((σ).baseChange B) (j z.val) = algebraMap B (B ⊗[ℚ] A) (NL B z.val)
  rw [D.cmScalarTensorHom_conjugation L B, ← map_mul, ← algebraMap_conjugateNorm,
    j.commutes]

theorem clozelCMScalarSimilitudes_commute (z : (B ⊗[ℚ] L)ˣ) (g : ((σ).baseChange B).similitudes) :
    Commute (D.clozelCMScalarSimilitudes L B z) g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (cmScalarTensorHom_commute (F := F) L B z.val g.val.1.val).eq
  · exact mul_comm _ _

@[simp] theorem clozelCMScalarSimilitudes_multiplier (z : (B ⊗[ℚ] L)ˣ) :
    ((σ).baseChange B).multiplier (D.clozelCMScalarSimilitudes L B z) = Units.map (NL B) z :=
  rfl

/-- Imaginary quadratic scalar units as represented rational group-scheme points. -/
def clozelCMScalarPoints : (B ⊗[ℚ] L)ˣ →* GroupScheme.affinePoints D.rationalGroupScheme B :=
  (D.rationalAffinePointsEquiv B).symm.toMonoidHom.comp (D.clozelCMScalarSimilitudes L B)

theorem clozelCMScalarSimilitudes_naturality {B' : CommAlgCat ℚ} (a : B ⟶ B')
    (z : (B ⊗[ℚ] L)ˣ) :
    (σ).baseChangeMap a (D.clozelCMScalarSimilitudes L B z) =
      D.clozelCMScalarSimilitudes L B'
        (Units.map (Algebra.TensorProduct.map a.hom (AlgHom.id ℚ L)).toMonoidHom z) := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact cmScalarTensorHom_naturality (F := F) L B a z.val
  · apply Units.ext
    exact (Langlands.Algebra.conjugateNorm_naturality (cmConjugation ℚ L)
      (cmConjugation_involutive ℚ L) (cmConjugation_fixed_is_rational L) B a.hom z.val).symm

section LocalChart

open KottwitzUnramified Langlands.Global.AdelicFunctoriality
open scoped NumberField FiniteExtension

variable {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

local notation "P" => rationalPrimePlace p
local notation "Qp" => (P).adicCompletion ℚ

/-- In every local matrix chart the quadratic scalar acts through the
completion embedding at the prime of the restricted CM embedding. -/
theorem pointUnit_clozelCMScalarSimilitudes
    (c : PlaceCharts F A P n) (φ : F →+* ℂ) (z : (Qp ⊗[ℚ] L)ˣ) :
    let u := harrisPlace p θ (φ.comp (algebraMap L F))
    let w := harrisPlace p θ φ
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ).2
    (pointUnit c (D.clozelCMScalarSimilitudes L (CommAlgCat.of ℚ Qp) z) :
      MatrixProduct F P n) w =
      algebraMap (w.1.adicCompletion F) (Matrix (Fin n) (Fin n) (w.1.adicCompletion F))
        (FiniteExtension.completionMap u.1 w.1 (finiteTensorMap P z.val u)) := by
  dsimp only
  let u := harrisPlace p θ (φ.comp (algebraMap L F))
  let w := harrisPlace p θ φ
  letI : u.1.asIdeal.LiesOver (P).asIdeal := u.2
  letI : w.1.asIdeal.LiesOver (P).asIdeal := w.2
  letI : w.1.asIdeal.LiesOver u.1.asIdeal := (harrisPlaceOverRestriction (L := L) θ φ).2
  let j := cmScalarTensorHom (F := F) (A := A) L (CommAlgCat.of ℚ Qp)
  let a := algebraMap (w.1.adicCompletion F) (Matrix (Fin n) (Fin n) (w.1.adicCompletion F))
  change chartEquiv c (j z.val) w =
    a (FiniteExtension.completionMap u.1 w.1 (finiteTensorMap P z.val u))
  generalize z.val = x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b l =>
      have hcomp := DFunLike.congr_fun
        (ClassFieldTheory.Global.CompletionTower.completionMap_comp P u.1 w.1) b
      change FiniteExtension.completionMap u.1 w.1 (FiniteExtension.completionMap P u.1 b) =
        FiniteExtension.completionMap P w.1 b at hcomp
      change c w (PlaceTensor.placeTensorEquiv (K := F) P A
        (b ⊗ₜ[ℚ] algebraMap F A (algebraMap L F l)) w) =
          a (FiniteExtension.completionMap u.1 w.1 (finiteTensorMap P (b ⊗ₜ[ℚ] l) u))
      rw [PlaceTensor.placeTensorEquiv_tmul, finiteTensorMap_tmul, map_mul, hcomp,
        FiniteExtension.completionMap_coe]
      have htmul (x : w.1.adicCompletion F) (r : F) :
          x ⊗ₜ[F] algebraMap F A r =
            algebraMap (w.1.adicCompletion F) (w.1.adicCompletion F ⊗[F] A)
              (x * algebraMap F (w.1.adicCompletion F) r) := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, mul_comm]
      rw [htmul, AlgEquiv.commutes]
  | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy]

end LocalChart

local notation "R" => CommRingCat.of ℚ
local notation "RL" => CommRingCat.of L
local notation "Tₗ" => (Gm (Spec RL)).toGrp

private local instance : IsAffine (Tₗ).X.left := by
  have : IsAffine (Gm.relativeLaurent RL).left := by
    dsimp [Gm.relativeLaurent]
    infer_instance
  exact IsAffine.of_isIso (Gm.relativeLaurentIso RL).hom.left

private def cmWeilPointsToTensor : (AffineWeil.pointFunctor ℚ L Tₗ).obj B →* (B ⊗[ℚ] L)ˣ :=
  (Units.map (Algebra.TensorProduct.comm ℚ L B).toMonoidHom).comp
    (Gm.affineUnitsEquiv RL ((AffineWeil.tensorFunctor ℚ L).obj B)).toMonoidHom

private theorem cmWeilPointsToTensor_naturality {B' : CommAlgCat ℚ} (a : B ⟶ B')
    (z : (AffineWeil.pointFunctor ℚ L Tₗ).obj B) :
    cmWeilPointsToTensor L B' ((AffineWeil.pointFunctor ℚ L Tₗ).map a z) =
      Units.map (Algebra.TensorProduct.map a.hom (AlgHom.id ℚ L)).toMonoidHom
        (cmWeilPointsToTensor L B z) := by
  let e := (AffineWeil.tensorFunctor ℚ L).map a
  let x := Gm.affineUnitsEquiv RL ((AffineWeil.tensorFunctor ℚ L).obj B) z
  have h := Gm.affineUnitsEquiv_naturality RL e z
  change Units.map (Algebra.TensorProduct.comm ℚ L B').toMonoidHom
      (Gm.affineUnitsEquiv RL ((AffineWeil.tensorFunctor ℚ L).obj B')
        (GroupScheme.affinePointMap Tₗ e z)) = _
  rw [h]
  apply Units.ext
  change (Algebra.TensorProduct.comm ℚ L B')
      ((Algebra.TensorProduct.lTensor (S := L) L a.hom) x.val) =
    Algebra.TensorProduct.map a.hom (AlgHom.id ℚ L) ((Algebra.TensorProduct.comm ℚ L B) x.val)
  generalize x.val = y
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul l b => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private def cmScalarTransformation :
    AffineWeil.pointFunctor ℚ L Tₗ ⟶ (σ).similitudeFunctor where
  app B := GrpCat.ofHom ((D.clozelCMScalarSimilitudes L B).comp (cmWeilPointsToTensor L B))
  naturality {B B'} a := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro z
    change D.clozelCMScalarSimilitudes L B'
      (cmWeilPointsToTensor L B' ((AffineWeil.pointFunctor ℚ L Tₗ).map a z)) =
      (σ).baseChangeMap a (D.clozelCMScalarSimilitudes L B (cmWeilPointsToTensor L B z))
    rw [cmWeilPointsToTensor_naturality, D.clozelCMScalarSimilitudes_naturality]

/-- The imaginary quadratic scalar map from the Weil restriction of the multiplicative group. -/
def clozelCMScalarSchemeHom : AffineWeil.groupScheme ℚ L Tₗ ⟶ D.rationalGroupScheme :=
  Corepresented.groupSchemeMap (AffineWeil.corepresentableBy ℚ L Tₗ)
    ((σ).similitudeCorepresentableBy D.rationalBasis) (D.cmScalarTransformation L)

theorem clozelCMScalarSchemeHom_points
    (z : GroupScheme.affinePoints (AffineWeil.groupScheme ℚ L Tₗ) B) :
    D.rationalAffinePointsEquiv B
      (GroupScheme.affinePointsTarget (AffineWeil.groupScheme ℚ L Tₗ)
        (D.clozelCMScalarSchemeHom L) B z) =
      D.clozelCMScalarSimilitudes L B
        (cmWeilPointsToTensor L B (AffineWeil.pointsEquiv ℚ L Tₗ B z)) :=
  Corepresented.groupSchemeMap_affinePoints (AffineWeil.corepresentableBy ℚ L Tₗ)
    ((σ).similitudeCorepresentableBy D.rationalBasis) (D.cmScalarTransformation L) z

open Langlands.Global in
private def cmIdelesEquiv : AdelicGroupPoints L Tₗ ≃ₜ* Ideles L := by
  let : LocallyCompactSpace (Adeles L) := adeles_locallyCompactSpace L
  let : T2Space (Adeles L) := adeles_t2Space L
  let : LocallyCompactSpace (Ideles L) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let Bₐ := CommAlgCat.of L (Adeles L)
  let e : AdelicGroupPoints L Tₗ ≃* Ideles L := Gm.affineUnitsEquiv RL Bₐ
  have h : Continuous e := Gm.continuous_affineUnitsEquiv RL Bₐ
  exact { toMulEquiv := e, continuous_toFun := h, continuous_invFun :=
    e.toEquiv.continuous_symm_iff.mpr (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective h) }

open Langlands.Global in
private def cmAdelicWeilEquiv : AdelicGroupPoints ℚ (AffineWeil.groupScheme ℚ L Tₗ) ≃ₜ* Ideles L :=
  (AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ L Tₗ).trans (cmIdelesEquiv L)

open Langlands.Global in
/-- The imaginary quadratic scalar inclusion on the actual ideles. -/
def clozelCMScalarIdeles : Ideles L →ₜ* AdelicGroupPoints ℚ D.rationalGroupScheme :=
  (AdelicGroupPoints.map ℚ _ _ (D.clozelCMScalarSchemeHom L)).comp
    ⟨(cmAdelicWeilEquiv L).symm.toMonoidHom, (cmAdelicWeilEquiv L).symm.continuous⟩

open Langlands.Global in
private def cmAdelicTensorUnits (a : Ideles L) : (L ⊗[ℚ] Adeles ℚ)ˣ :=
  let Bₐ := CommAlgCat.of ℚ (Adeles ℚ)
  Gm.affineUnitsEquiv RL ((AffineWeil.tensorFunctor ℚ L).obj Bₐ)
    (AffineWeil.pointsEquiv ℚ L Tₗ (Adeles ℚ) ((cmAdelicWeilEquiv L).symm a))

open Langlands.Global in
private theorem cmAdelicTensorUnits_map (a : Ideles L) :
    Units.map (numberFieldAdeleTensorMap ℚ L).toMonoidHom (cmAdelicTensorUnits L a) = a := by
  let u := (cmAdelicWeilEquiv L).symm a
  let v := AffineWeil.pointsEquiv ℚ L Tₗ (Adeles ℚ) u
  have h := Gm.affineUnitsEquiv_naturality RL
    (CommAlgCat.ofHom (numberFieldAdeleTensorMap ℚ L)) v
  exact h.symm.trans ((cmAdelicWeilEquiv L).apply_symm_apply a)

open Langlands.Global in
private theorem clozelCMScalarIdeles_affinePointMap (a : Ideles L)
    (b : CommAlgCat.of ℚ (Adeles ℚ) ⟶ B) :
    D.rationalAffinePointsEquiv B (D.rationalGroupScheme.affinePointMap b
      (D.clozelCMScalarIdeles L a)) =
      D.clozelCMScalarSimilitudes L B (Units.map
        ((Algebra.TensorProduct.comm ℚ L B).toMonoidHom.comp
          (Algebra.TensorProduct.lTensor (S := L) L b.hom).toMonoidHom)
        (cmAdelicTensorUnits L a)) := by
  let W := AffineWeil.groupScheme ℚ L Tₗ
  let Bₐ := CommAlgCat.of ℚ (Adeles ℚ)
  let u := (cmAdelicWeilEquiv L).symm a
  let f := D.clozelCMScalarSchemeHom L
  change D.rationalAffinePointsEquiv B
    (D.rationalGroupScheme.affinePointMap b (W.affinePointsTarget f Bₐ u)) = _
  rw [show D.rationalGroupScheme.affinePointMap b (W.affinePointsTarget f Bₐ u) =
    W.affinePointsTarget f B (W.affinePointMap b u) from
      (DFunLike.congr_fun (W.affinePointsTarget_naturality f b) u).symm,
    D.clozelCMScalarSchemeHom_points]
  apply congrArg (D.clozelCMScalarSimilitudes L B)
  let v := AffineWeil.pointsEquiv ℚ L Tₗ (Adeles ℚ) u
  have hn := AffineWeil.pointsEquiv_naturality ℚ L Tₗ b.hom u
  have hu := Gm.affineUnitsEquiv_naturality RL ((AffineWeil.tensorFunctor ℚ L).map b) v
  exact congrArg (cmWeilPointsToTensor L B) hn |>.trans
    (congrArg (Units.map (Algebra.TensorProduct.comm ℚ L B).toMonoidHom) hu)

open Langlands.Global AdelicFunctoriality in
/-- The finite component of the adelic CM scalar map is the scalar point
whose tensor coordinates are the actual upper-field idele components. -/
theorem clozelCMScalarIdeles_atFinite (a : Ideles L) (p : Langlands.Global.FinitePlace ℚ)
    (z : (p.adicCompletion ℚ ⊗[ℚ] L)ˣ)
    (hz : ∀ q : FinitePlacesAbove L p,
      finiteTensorMap p z.val q = ((finiteIdeleProjection L q.1 a : (q.1.adicCompletion L)ˣ) :
        q.1.adicCompletion L)) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ (p.adicCompletion ℚ))
      (AdelicGroupPoints.atPlace ℚ D.rationalGroupScheme (.inr p)
        (D.clozelCMScalarIdeles L a)) =
      D.clozelCMScalarSimilitudes L (CommAlgCat.of ℚ (p.adicCompletion ℚ)) z := by
  let Bp := CommAlgCat.of ℚ (p.adicCompletion ℚ)
  have he := D.clozelCMScalarIdeles_affinePointMap L Bp a
    (CommAlgCat.ofHom (adeleFiniteEvaluation ℚ p))
  change D.rationalAffinePointsEquiv Bp
    (D.rationalGroupScheme.affinePointMap (CommAlgCat.ofHom (adeleFiniteEvaluation ℚ p))
      (D.clozelCMScalarIdeles L a)) = _
  rw [he]
  apply congrArg (D.clozelCMScalarSimilitudes L Bp)
  apply Units.ext
  apply ((completedTensorComparison ℚ L).1 p).1
  funext q
  rw [hz]
  change finiteTensorMap p
    (Algebra.TensorProduct.comm ℚ L (p.adicCompletion ℚ)
      (Algebra.TensorProduct.lTensor (S := L) L (adeleFiniteEvaluation ℚ p)
        (cmAdelicTensorUnits L a).val)) q = _
  rw [finiteTensorEvaluation]
  exact congrArg (fun x : Ideles L => x.val.2 q.1) (cmAdelicTensorUnits_map L a)

open Langlands.Global AdelicFunctoriality in
/-- A CM scalar idele with trivial infinite part has identity archimedean
components in the actual similitude group. -/
theorem clozelCMScalarIdeles_atInfinite_eq_one (a : Ideles L)
    (ha : a.val.1 = 1) (p : NumberField.InfinitePlace ℚ) :
    AdelicGroupPoints.atPlace ℚ D.rationalGroupScheme (.inl p)
      (D.clozelCMScalarIdeles L a) = 1 := by
  let Bp := CommAlgCat.of ℚ p.Completion
  apply (D.rationalAffinePointsEquiv Bp).injective
  change D.rationalAffinePointsEquiv Bp
    (D.rationalGroupScheme.affinePointMap (CommAlgCat.ofHom (adeleInfiniteEvaluation ℚ p))
      (D.clozelCMScalarIdeles L a)) = D.rationalAffinePointsEquiv Bp 1
  rw [D.clozelCMScalarIdeles_affinePointMap L Bp a
    (CommAlgCat.ofHom (adeleInfiniteEvaluation ℚ p)), map_one]
  rw [← (D.clozelCMScalarSimilitudes L Bp).map_one]
  apply congrArg (D.clozelCMScalarSimilitudes L Bp)
  apply Units.ext
  apply ((completedTensorComparison ℚ L).2 p).1
  funext q
  change infiniteTensorEquiv (L := L) p
    (Algebra.TensorProduct.comm ℚ L p.Completion
      (Algebra.TensorProduct.lTensor (S := L) L (adeleInfiniteEvaluation ℚ p)
        (cmAdelicTensorUnits L a).val)) q = infiniteTensorEquiv (L := L) p 1 q
  rw [infiniteTensorEvaluation, map_one]
  have h := congrArg (fun x : Ideles L => x.val.1 q.1) (cmAdelicTensorUnits_map L a)
  change (numberFieldAdeleTensorMap ℚ L (cmAdelicTensorUnits L a).val).1 q.1 = a.val.1 q.1 at h
  rw [h, ha]
  rfl

open Langlands.Global AdelicGroupPoints in
/-- Principal ideles of the imaginary quadratic subfield map to principal similitudes. -/
theorem clozelCMScalarIdeles_diagonal (a : Lˣ) :
    D.clozelCMScalarIdeles L (diagonalUnits L a) ∈ rationalSubgroup ℚ D.rationalGroupScheme := by
  let W := AffineWeil.groupScheme ℚ L Tₗ
  let e := (AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ L Tₗ).trans (cmIdelesEquiv L)
  let p := (Gm.affineUnitsEquiv RL (CommAlgCat.of L L)).symm a
  let q := (AdelicWeilRestriction.rationalPointsEquiv ℚ L Tₗ).symm p
  have he : e (rational ℚ W q) = diagonalUnits L a := by
    change Gm.affineUnitsEquiv RL (CommAlgCat.of L (Adeles L))
      (AdelicWeilRestriction.adelicPointsEquiv ℚ L Tₗ (rational ℚ W q)) = _
    rw [AdelicWeilRestriction.adelicPointsEquiv_rational]
    rw [show AdelicWeilRestriction.rationalPointsEquiv ℚ L Tₗ q = p from
      (AdelicWeilRestriction.rationalPointsEquiv ℚ L Tₗ).apply_symm_apply p]
    change Gm.affineUnitsEquiv RL (CommAlgCat.of L (Adeles L))
      (GroupScheme.affinePointMap Tₗ (CommAlgCat.ofHom (Algebra.ofId L (Adeles L))) p) = _
    rw [Gm.affineUnitsEquiv_naturality,
      show Gm.affineUnitsEquiv RL (CommAlgCat.of L L) p = a from
        (Gm.affineUnitsEquiv RL (CommAlgCat.of L L)).apply_symm_apply a] <;> rfl
  have hq : e.symm (diagonalUnits L a) = rational ℚ W q := by
    apply e.injective
    rw [e.apply_symm_apply, he]
  refine ⟨GroupScheme.affinePointsTarget W (D.clozelCMScalarSchemeHom L)
    (CommAlgCat.of ℚ ℚ) q, ?_⟩
  change rational ℚ D.rationalGroupScheme _ =
    AdelicGroupPoints.map ℚ W _ (D.clozelCMScalarSchemeHom L) (e.symm (diagonalUnits L a))
  rw [hq]
  exact DFunLike.congr_fun (rational_naturality ℚ W (D.clozelCMScalarSchemeHom L)) q

open Langlands.Global in
theorem clozelCMScalarIdeles_commute (a : Ideles L)
    (g : AdelicGroupPoints ℚ D.rationalGroupScheme) :
    Commute (D.clozelCMScalarIdeles L a) g := by
  let Bₐ := CommAlgCat.of ℚ (Adeles ℚ)
  let W := AffineWeil.groupScheme ℚ L Tₗ
  let e := (AdelicWeilRestriction.adelicPointsContinuousEquiv ℚ L Tₗ).trans (cmIdelesEquiv L)
  let u := e.symm a
  change D.clozelCMScalarIdeles L a * g = g * D.clozelCMScalarIdeles L a
  apply (D.rationalAffinePointsEquiv Bₐ).injective
  rw [map_mul, map_mul]
  change Commute (D.rationalAffinePointsEquiv Bₐ
    (GroupScheme.affinePointsTarget W (D.clozelCMScalarSchemeHom L) Bₐ u))
    (D.rationalAffinePointsEquiv Bₐ g)
  rw [D.clozelCMScalarSchemeHom_points]
  exact D.clozelCMScalarSimilitudes_commute L Bₐ _ _

open Langlands.Global

local notation "Gₐ" => AdelicGroupPoints ℚ D.rationalGroupScheme
local notation "Zₐ" => Subgroup.center Gₐ

/-- The imaginary quadratic scalars in the centre of the full adelic group. -/
def clozelCMScalarCentreMap : Ideles L →ₜ* Zₐ where
  toMonoidHom := (D.clozelCMScalarIdeles L).toMonoidHom.codRestrict Zₐ (fun a =>
    Subgroup.mem_center_iff.mpr (fun g => (D.clozelCMScalarIdeles_commute L a g).eq.symm))
  continuous_toFun := (D.clozelCMScalarIdeles L).continuous.subtype_mk _

/-- Restriction of a central character to the imaginary quadratic scalar ideles. -/
def clozelCMScalarHeckeCharacter
    (D' : CentralSimpleUnitaryData E F A n)
    (L' : Type) [Field L'] [NumberField L'] [IsTotallyComplex L'] [IsQuadraticExtension ℚ L']
    [Algebra L' F]
    (ω : Subgroup.center (AdelicGroupPoints ℚ D'.rationalGroupScheme) →ₜ* ℂˣ)
    (hω : ∀ z : Subgroup.center (AdelicGroupPoints ℚ D'.rationalGroupScheme),
      (z : AdelicGroupPoints ℚ D'.rationalGroupScheme) ∈
        AdelicGroupPoints.rationalSubgroup ℚ D'.rationalGroupScheme → ω z = 1) :
    HeckeCharacter L' :=
  HeckeCharacter.ofIdeleCharacter (ω.comp (D'.clozelCMScalarCentreMap L'))
    (fun a => hω (D'.clozelCMScalarCentreMap L' (diagonalUnits L' a))
      (D'.clozelCMScalarIdeles_diagonal L' a))

/-- Pull the resulting character of the imaginary quadratic subfield back by the norm. -/
def clozelCMScalarNormCharacter
    (D' : CentralSimpleUnitaryData E F A n)
    (L' : Type) [Field L'] [NumberField L'] [IsTotallyComplex L'] [IsQuadraticExtension ℚ L']
    [Algebra L' F]
    (ω : Subgroup.center (AdelicGroupPoints ℚ D'.rationalGroupScheme) →ₜ* ℂˣ)
    (hω : ∀ z : Subgroup.center (AdelicGroupPoints ℚ D'.rationalGroupScheme),
      (z : AdelicGroupPoints ℚ D'.rationalGroupScheme) ∈
        AdelicGroupPoints.rationalSubgroup ℚ D'.rationalGroupScheme → ω z = 1) :
    HeckeCharacter F :=
  HeckeCharacter.normComp (L := F) (clozelCMScalarHeckeCharacter D' L' ω hω)

/-- On each finite component the CM scalar norm character evaluates the scalar
Hecke character at the local norm. -/
theorem clozelCMScalarNormCharacter_finiteComponent
    (ω : Zₐ →ₜ* ℂˣ)
    (hω : ∀ z : Zₐ, (z : Gₐ) ∈ AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme →
      ω z = 1)
    (p : Langlands.Global.FinitePlace L)
    (w : AdelicFunctoriality.FinitePlacesAbove F p) (x : (FiniteCompletion F w.1)ˣ) :
    (clozelCMScalarNormCharacter D L ω hω).finiteComponent w.1 x =
      (clozelCMScalarHeckeCharacter D L ω hω).finiteComponent p
        (AdelicFunctoriality.FiniteExtension.localUnitNorm p w.1 x) :=
  HeckeCharacter.normComp_finiteComponent (clozelCMScalarHeckeCharacter D L ω hω) p w x

/-- Algebraicity of the imaginary quadratic scalar character passes to the
character of the full CM field obtained by the norm. -/
theorem isAlgebraic_clozelCMScalarNormCharacter
    (ω : Zₐ →ₜ* ℂˣ)
    (hω : ∀ z : Zₐ, (z : Gₐ) ∈ AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme →
      ω z = 1)
    (hωL : Harris.IsAlgebraic (clozelCMScalarHeckeCharacter D L ω hω)) :
    Harris.IsAlgebraic (clozelCMScalarNormCharacter D L ω hω) := by
  have hone : Harris.IsAlgebraic (1 : HeckeCharacter F) := by
    refine ⟨0, ?_⟩
    apply DFunLike.ext
    intro x
    rw [InfinityType.toCharacter_apply]
    simp [HeckeCharacter.atInfinity, HeckeCharacter.onIdeles]
  have h := (Harris.normTwistInfinity L F (1 : HeckeCharacter F)
    (clozelCMScalarHeckeCharacter D L ω hω) 0 0).1
      ((Harris.isAlgebraicAfterTwist_zero_iff _).mpr hone)
      ((Harris.isAlgebraicAfterTwist_zero_iff _).mpr hωL)
  apply (Harris.isAlgebraicAfterTwist_zero_iff _).mp
  have h1 : (1 : HeckeCharacter F) *
      HeckeCharacter.normComp (L := F) (clozelCMScalarHeckeCharacter D L ω hω) =
      HeckeCharacter.normComp (L := F) (clozelCMScalarHeckeCharacter D L ω hω) :=
    DFunLike.ext _ _ fun x =>
      one_mul (HeckeCharacter.normComp (L := F) (clozelCMScalarHeckeCharacter D L ω hω) x)
  rw [h1] at h
  exact h

/-- At places above an unramified scalar component, the pullback is independent
of the choice of local unit of a given valuation. -/
theorem clozelCMScalarNormCharacter_finiteComponent_eq_of_valued_eq
    (ω : Zₐ →ₜ* ℂˣ)
    (hω : ∀ z : Zₐ, (z : Gₐ) ∈ AdelicGroupPoints.rationalSubgroup ℚ D.rationalGroupScheme →
      ω z = 1)
    (p : Langlands.Global.FinitePlace L) (w : AdelicFunctoriality.FinitePlacesAbove F p)
    (hp : (clozelCMScalarHeckeCharacter D L ω hω).IsUnramifiedAt p)
    {x y : (FiniteCompletion F w.1)ˣ}
    (h : Valued.v (x : FiniteCompletion F w.1) = Valued.v (y : FiniteCompletion F w.1)) :
    (clozelCMScalarNormCharacter D L ω hω).finiteComponent w.1 x =
      (clozelCMScalarNormCharacter D L ω hω).finiteComponent w.1 y :=
  HeckeCharacter.finiteComponent_eq_of_valued_eq _ (HeckeCharacter.normComp_isUnramifiedAt _ p hp w) h

end Langlands.Shimura.CentralSimpleUnitaryData
