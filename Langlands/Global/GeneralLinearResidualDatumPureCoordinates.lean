import Langlands.Global.GeneralLinearResidualDatumPureLevi
import Langlands.Global.Factors.CuspidalPairEisensteinJointBridge
import Langlands.Representation.Shahidi.IntertwiningInduced

/-! # Joint coordinates for pure cuspidal products on a repeated Levi -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Langlands.Global.GeneralLinearResidual
open NumberField Automorphic InfinitePlaceFamily CuspidalPairEisenstein CuspidalPairPoles
  AdelicBlockParabolic FiniteAdelicGL Semilocal Shahidi FiniteTensor
open Langlands.NormalizedIntertwining.Archimedean Stages
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

attribute [local instance] jointRationalGroup jointContinuousGroup jointSmoothGroup jointFormsGroup
  jointStableGroup jointSpaceGroup jointFiniteGroup leviCoefficientsAddCommGroup

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r : ℕ} {T : CuspidalOperatorRealization F r}
  (D : CuspidalSpectralPresentation.{0,0} T) (hD : HasIrreducibleAdmissibleComponents D)
  {S : Finset (FinitePlace F)} (hS : D.exceptional ⊆ S)

local notation "B" => blockShape r r
local notation "Bv" => Shahidi.UnramifiedSection.shape r r

/-- The finite coordinates at `S` inserted into the finite part of the given
cuspidal representation, with its specified factors elsewhere. -/
def pureFiniteInsertion : (⨂[ℂ] v : S, D.localFactor v.1) →ₗ[ℂ]
    T.finiteInfiniteDecomposition.finite.toSubmodule :=
  (D.finiteTensorEquiv hD).toLinearEquiv.toLinearMap.comp
    (RestrictedTensor.of ℂ (fun v => D.localFactor v) D.tensorExceptional D.reference
      ⟨S,D.unramified.exceptional_subset.trans hS⟩)

/-- Finite tensor of two copies at every selected place. -/
abbrev PurePairSpace (S : Finset (FinitePlace F)) :=
  ⨂[ℂ] v : S, ⨂[ℂ] i, pairCarrier (D.localFactor v.1) (D.localFactor v.1) i

/-- Regroup the paired local coefficients into separate global finite vectors. -/
def purePairInsertion : PurePairSpace D S →ₗ[ℂ] PairFinite T T :=
  let V := fun (v : S) => pairCarrier (D.localFactor v.1) (D.localFactor v.1)
  (TensorProduct.map (pureFiniteInsertion D hD hS) (pureFiniteInsertion D hD hS)).comp
    ((pairInterchange V).trans (binaryLinearEquiv ℂ fun i => ⨂[ℂ] v, V v i)).toLinearMap

/-- Finite coordinates of a pair of pure vectors. -/
def pureFinitePair (p q : PureLeviInput D S) : PurePairSpace D S :=
  PiTensorProduct.tprod ℂ fun v => pairTensor (p.1 v) (q.1 v)

/-- The independent action at `S` on two copies of the same local factor. -/
def purePairAction (S : Finset (FinitePlace F)) :
    Representation ℂ (∀ v : S, (Bv).Levi (FiniteCompletion F v.1)) (PurePairSpace D S) :=
  external fun v : S => (Bv).blockTensor (pairFamily
    (SmoothRep.representation (D.localFactor v.1)) (SmoothRep.representation (D.localFactor v.1)))

/-- Translation of the retained coordinates is the actual finite action. -/
theorem pureFiniteInsertion_translate (a : ∀ v : S, D.localFactor v.1)
    (g : ∀ v : S, FiniteLocalGL F (r + 1) v.1) :
    pureFiniteInsertion D hD hS (PiTensorProduct.tprod ℂ fun v : S =>
      (D.localFactor v.1).representation (g v) (a v)) =
      D.finiteTensorEquiv hD (D.finiteTensorRepresentation (finiteAt F (r + 1) S g)
        (D.finitePure S hS a)) := by
  have hlocal : ∀ w ∉ S, localProjection F (r + 1) w (finiteAt F (r + 1) S g) ∈
      localIntegral F (r + 1) w := by
    intro w hw
    rw [localProjection_finiteAt_of_notMem _ _ _ hw]
    exact one_mem _
  unfold CuspidalSpectralPresentation.finitePure
  rw [tensorRepresentation_pure_of_mem F (r + 1) (fun v => (D.localFactor v).representation)
    D.tensorExceptional D.reference D.reference_fixed _ _ hlocal]
  simp only [localProjection_finiteAt]
  rfl

theorem purePairInsertion_tprod (a b : ∀ v : S, D.localFactor v.1) :
    purePairInsertion D hD hS (PiTensorProduct.tprod ℂ fun v => pairTensor (a v) (b v)) =
      pureFiniteInsertion D hD hS (PiTensorProduct.tprod ℂ a) ⊗ₜ
        pureFiniteInsertion D hD hS (PiTensorProduct.tprod ℂ b) := by
  let V := fun (v : S) => pairCarrier (D.localFactor v.1) (D.localFactor v.1)
  let W := fun i => ⨂[ℂ] v, V v i
  let ins := pureFiniteInsertion D hD hS
  have h := pairInterchange_tprod V (fun v => pairVector (a v) (b v))
  have e := (congrArg (binaryLinearEquiv ℂ W) h).trans (binaryLinearEquiv_tprod ℂ W _)
  exact (congrArg (TensorProduct.map ins ins) e).trans (TensorProduct.map_tmul _ _ _ _)

theorem purePairInsertion_action (p q : PureLeviInput D S)
    (g : ∀ v : S, (Bv).Levi (FiniteCompletion F v.1)) :
    purePairInsertion D hD hS (purePairAction D S g (pureFinitePair D p q)) =
      D.finiteTensorEquiv hD (D.finiteTensorRepresentation
        (finiteAt F (r + 1) S fun v => g v (0 : Fin 2)) (D.finitePure S hS p.1)) ⊗ₜ
      D.finiteTensorEquiv hD (D.finiteTensorRepresentation
        (finiteAt F (r + 1) S fun v => g v (1 : Fin 2)) (D.finitePure S hS q.1)) := by
  let ρ := fun v : S => SmoothRep.representation (D.localFactor v.1)
  let σ := fun v : S => (Bv).blockTensor (pairFamily (ρ v) (ρ v))
  let a := fun v : S => ρ v (g v (0 : Fin 2)) (p.1 v)
  let b := fun v : S => ρ v (g v (1 : Fin 2)) (q.1 v)
  have he : purePairAction D S g (pureFinitePair D p q) =
      PiTensorProduct.tprod ℂ fun v => pairTensor (a v) (b v) := by
    refine (external_tprod σ g (fun v => pairTensor (p.1 v) (q.1 v))).trans ?_
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun v =>
      blockTensor_pairTensor (Nat.succ_pos r) (Nat.succ_pos r) (ρ v) (ρ v) (g v) (p.1 v) (q.1 v))
  refine ((congrArg (purePairInsertion D hD hS) he).trans
    (purePairInsertion_tprod D hD hS a b)).trans ?_
  exact congrArg₂ (TensorProduct.tmul ℂ)
    (pureFiniteInsertion_translate D hD hS p.1 (fun v => g v (0 : Fin 2)))
    (pureFiniteInsertion_translate D hD hS q.1 (fun v => g v (1 : Fin 2)))

variable {π : ∀ i : Index F, Blocks (placeField i) (blockShape r r)}
  (e₀ : ∀ i, (π i (0 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
  (e₁ : ∀ i, (π i (1 : Fin 2)).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)

/-- Infinite coordinates in the two chosen block models. -/
def pureInfiniteFactors (p q : PureLeviInput D S) (i : Index F) : ∀ b, (π i b).KFinite
  | (0 : Fin 2) => (e₀ i).symm (p.2 i)
  | (1 : Fin 2) => (e₁ i).symm (q.2 i)

def pureInfinitePair (p q : PureLeviInput D S) (i : Index F) : LeviCoefficients (π i) :=
  PiTensorProduct.tprod ℂ (pureInfiniteFactors D e₀ e₁ p q i)

/-- The full Levi point with given finite and archimedean arguments and
identity entries at the omitted places. -/
def pureLeviPoint (g : ∀ v : S, (Bv).Levi (FiniteCompletion F v.1))
    (m : JointLevi (placeField (K := F)) B) : FullLevi F B :=
  fun b => jointLeviInclusion m b * semilocalAt F ((B).size b) S (fun v => g v b)

private theorem pureBlock_eval {ρ : ∀ i : Index F, Block (placeField i) (r + 1)}
    (e : ∀ i, (ρ i).KFinite ≃ₗ[ℂ] T.placeDensityModels.subspace i)
    (p : PureLeviInput D S) (d : FiniteAdelicGL F (r + 1)) (z : AdelicGL F (r + 1)) :
    realizationEval T.realization z (blockTensorEquiv T e (D.finiteTensorEquiv hD
      (D.finiteTensorRepresentation d (D.finitePure S hS p.1)) ⊗ₜ
        PiTensorProduct.tprod ℂ fun i => (e i).symm (p.2 i))) =
      realizationEval T.realization (z * AdelicGL.ofFinite F (r + 1) d)
        (poleEqualPureVector D hD hS p.1 p.2) := by
  have he := blockTensorEquiv_tmul_tprod T e (D.finiteTensorEquiv hD
    (D.finiteTensorRepresentation d (D.finitePure S hS p.1))) (fun i => (e i).symm (p.2 i))
  simp only [LinearEquiv.apply_symm_apply] at he
  refine (congrArg (realizationEval T.realization z) (he.trans
    (D.allPlaceTensorEquiv_finite hD d (D.finitePure S hS p.1)
      (PiTensorProduct.tprod ℂ p.2)))).trans ?_
  exact T.realization.evaluate_finiteRepresentation d _ z

set_option maxHeartbeats 6000000 in
/-- Evaluating the joint coefficient in these coordinates gives the product
of the original cusp forms on the full Levi. -/
theorem purePair_realization (p q : PureLeviInput D S)
    (g : ∀ v : S, (Bv).Levi (FiniteCompletion F v.1)) (m : JointLevi (placeField (K := F)) B) :
    cuspidalJointRealization e₀ e₁
      (purePairInsertion D hD hS (purePairAction D S g (pureFinitePair D p q)) ⊗ₜ
        PiTensorProduct.tprod ℂ (pureInfinitePair D e₀ e₁ p q)) m =
    leviCuspProduct T T (poleEqualPureVector D hD hS p.1 p.2)
      (poleEqualPureVector D hD hS q.1 q.2) (pureLeviPoint g m) := by
  let d := fun b : Fin 2 => finiteAt F ((B).size b) S fun v => g v b
  let a₀ := D.finiteTensorRepresentation (d 0) (D.finitePure S hS p.1)
  let a₁ := D.finiteTensorRepresentation (d 1) (D.finitePure S hS q.1)
  let f := pureInfiniteFactors D e₀ e₁ p q
  have he := congrArg (fun u : PairFinite T T => cuspidalJointRealization e₀ e₁
    (u ⊗ₜ PiTensorProduct.tprod ℂ (pureInfinitePair D e₀ e₁ p q)) m)
    (purePairInsertion_action D hD hS p q g)
  refine (he.trans (cuspidalJointRealization_tmul_tprod e₀ e₁
    (D.finiteTensorEquiv hD a₀) (D.finiteTensorEquiv hD a₁) f m)).trans ?_
  exact congrArg₂ (· * ·)
    (pureBlock_eval D hD hS e₀ p (d 0) (jointLeviInclusion m (0 : Fin 2)))
    (pureBlock_eval D hD hS e₁ q (d 1) (jointLeviInclusion m (1 : Fin 2)))

end Langlands.Global.GeneralLinearResidual
