import Langlands.Representation.Plancherel.ActualCommonLeviCompactTensor
import Langlands.Representation.Plancherel.ActualConjugateLeviTensor
import Langlands.Representation.Plancherel.DynamicCommonLeviCompactBaseChange
import Langlands.Representation.Plancherel.ActualConjugateLeviRepresentativeTransport

/-! # Fixed compact carriers under a change of inducing representative -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel.ActualCommonLeviCompactTensor

open Aubert.General Induction StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor UnramifiedOperatorFamily

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ, ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  {A : SmoothRep.{0, u, uV} ℂ (levi χ)} {B : SmoothRep.{0, u, uW} ℂ (levi χ)}

local notation "h₀" => commonDecomposition χ ψ hψ
local notation "hU₀" => radical_isClosed ψ

/-- The smooth-dual companion of a twisted inducing equivalence: the twist of `Ǎ` by `τ⁻¹`
is identified with `B̌` by inverse pullback along `a`. -/
abbrev dualBaseChangeEquiv (τ : unramifiedCharacters (normCharacters χ))
    (a : (twistObject χ τ A).representation.Equiv B.representation) :
    (twistObject χ τ⁻¹ A.contragredient).representation.Equiv
      B.contragredient.representation :=
  (dualTwistEquiv χ τ A).symm.trans (smoothContragredientEquiv a.symm)

set_option maxHeartbeats 3200000 in
/-- **The compact chart of a transported coefficient.** Let `e` identify the twist of `A` by
`z` with the twist of `B` by `w`, and let `a` identify the twist of `A` by `τ` with `B`, with
the same underlying linear map. Then reading the coefficient transport along `e` in the fixed
compact charts is the tensor product of the compact base changes along `a` and along its
smooth-dual companion. -/
theorem compactTensorEquiv_coefficientCongr (z w τ : unramifiedCharacters (normCharacters χ))
    (e : (twistObject χ z A).representation.Equiv (twistObject χ w B).representation)
    (a : (twistObject χ τ A).representation.Equiv B.representation)
    (ha : ∀ v : A, e v = a v) (v : coefficientFiber χ ψ hψ A z) :
    compactTensorEquiv χ hG K hK ψ hψ hψK B w
        (ActualConjugateLeviTensor.coefficientCongr (h₀) (hU₀)
          (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e v) =
      TensorProduct.map (compactBaseChange χ K hK ψ hψ τ a).toLinearMap
        (compactBaseChange χ K hK ψ hψ τ⁻¹ (dualBaseChangeEquiv χ τ a)).toLinearMap
        (compactTensorEquiv χ hG K hK ψ hψ hψK A z v) := by
  have := quotientCompact K hK ψ hψK
  have hinv : ∀ y : B, e.symm y = a.symm y := by
    intro y
    have h1 : e (a.symm y) = y := (ha _).trans (a.toLinearEquiv.apply_symm_apply y)
    have h2 : e.symm (e (a.symm y)) = a.symm y := e.toLinearEquiv.symm_apply_apply _
    rw [h1] at h2
    exact h2
  obtain ⟨t, rfl⟩ := (tensorEquiv χ hG K hK ψ hψ hψK A z).toLinearEquiv.surjective v
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f ℓ =>
      change compactTensorEquiv χ hG K hK ψ hψ hψK B w
          (ActualConjugateLeviTensor.coefficientCongr (h₀) (hU₀)
            (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e
            (tensorEquiv χ hG K hK ψ hψ hψK A z (f ⊗ₜ[ℂ] ℓ))) =
        TensorProduct.map (compactBaseChange χ K hK ψ hψ τ a).toLinearMap
          (compactBaseChange χ K hK ψ hψ τ⁻¹ (dualBaseChangeEquiv χ τ a)).toLinearMap
          (compactTensorEquiv χ hG K hK ψ hψ hψK A z
            (tensorEquiv χ hG K hK ψ hψ hψK A z (f ⊗ₜ[ℂ] ℓ)))
      have hcc := ActualConjugateLeviTensor.coefficientCongr_tmul (h₀) (hU₀)
        (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e f ℓ
      change compactTensorEquiv χ hG K hK ψ hψ hψK B w
          (ActualConjugateLeviTensor.coefficientCongr (h₀) (hU₀)
            (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e
            (leviNormalizedProductInductionTensorEquiv (h₀) (h₀) (hU₀) (hU₀)
              (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG)
              (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG)
              (twistObject χ z A) (twistObject χ z A).contragredient (f ⊗ₜ[ℂ] ℓ))) = _
      rw [hcc]
      change compactTensorEquiv χ hG K hK ψ hψ hψK B w
          (tensorEquiv χ hG K hK ψ hψ hψK B w _) = _
      rw [compactTensorEquiv_tmul, compactTensorEquiv_tmul, TensorProduct.map_tmul]
      congr 1
      · apply Subtype.ext
        apply Subtype.ext
        funext k
        change e (Induction.eval _ _ f (k : RationalPoint F G.X)) =
          a (Induction.eval _ _ f (k : RationalPoint F G.X))
        exact ha _
      · apply Subtype.ext
        apply Subtype.ext
        funext k
        apply Subtype.ext
        apply LinearMap.ext
        intro y
        change (Induction.eval _ _ ℓ (k : RationalPoint F G.X)).val (e.symm y) =
          (Induction.eval _ _ ℓ (k : RationalPoint F G.X)).val (a.symm y)
        rw [hinv]

/-- A twist by the trivial character is the identity on the carrier. -/
def trivialTwistEquiv (B : SmoothRep.{0, u, uW} ℂ (levi χ))
    (w : unramifiedCharacters (normCharacters χ))
    (hw : (parameterTransport χ w).val.toMonoidHom = 1) :
    (twistObject χ w B).representation.Equiv B.representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ B) fun m => by
    ext y
    change ((parameterTransport χ w).val.toMonoidHom m : ℂ) • B.representation m y =
      B.representation m y
    rw [hw, MonoidHom.one_apply, Units.val_one, one_smul]

set_option maxHeartbeats 3200000 in
/-- **The compact chart of a coefficient transport onto a trivial twist.** If `e` identifies
the twist of `A` by `z` with the twist of `B` by a trivial character `w`, then reading the
coefficient transport along `e` in the fixed compact charts is the tensor product of the
compact base changes along `e`, followed by removal of the trivial twist, and along its
smooth-dual companion. -/
theorem compactTensorEquiv_coefficientCongr_trivial
    (z w : unramifiedCharacters (normCharacters χ))
    (e : (twistObject χ z A).representation.Equiv (twistObject χ w B).representation)
    (hw : (parameterTransport χ w).val.toMonoidHom = 1) (v : coefficientFiber χ ψ hψ A z) :
    compactTensorEquiv χ hG K hK ψ hψ hψK B w
        (ActualConjugateLeviTensor.coefficientCongr (h₀) (hU₀)
          (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e v) =
      TensorProduct.map
        (compactBaseChange χ K hK ψ hψ z (e.trans (trivialTwistEquiv χ B w hw))).toLinearMap
        (compactBaseChange χ K hK ψ hψ z⁻¹
          (dualBaseChangeEquiv χ z (e.trans (trivialTwistEquiv χ B w hw)))).toLinearMap
        (compactTensorEquiv χ hG K hK ψ hψ hψK A z v) :=
  compactTensorEquiv_coefficientCongr χ hG K hK ψ hψ hψK z w z e
    (e.trans (trivialTwistEquiv χ B w hw)) (fun _ => rfl) v

/-- The map of compact coefficient charts induced by an identification `a` of the twist of `A`
by `τ` with `B`: the compact base change along `a` on the vector factor and along its
smooth-dual companion on the dual factor. -/
def chartBaseChange (τ : unramifiedCharacters (normCharacters χ))
    (a : (twistObject χ τ A).representation.Equiv B.representation) :
    compactFiber χ K ψ hψ A →ₗ[ℂ] compactFiber χ K ψ hψ B :=
  TensorProduct.map (compactBaseChange χ K hK ψ hψ τ a).toLinearMap
    (compactBaseChange χ K hK ψ hψ τ⁻¹ (dualBaseChangeEquiv χ τ a)).toLinearMap

theorem chartBaseChange_tmul (τ : unramifiedCharacters (normCharacters χ))
    (a : (twistObject χ τ A).representation.Equiv B.representation)
    (f : CompactInductionPicture (h₀) K A) (l : CompactInductionPicture (h₀) K A.contragredient) :
    chartBaseChange χ K hK ψ hψ τ a (f ⊗ₜ[ℂ] l) =
      compactBaseChange χ K hK ψ hψ τ a f ⊗ₜ[ℂ]
        compactBaseChange χ K hK ψ hψ τ⁻¹ (dualBaseChangeEquiv χ τ a) l :=
  TensorProduct.map_tmul _ _ f l

set_option maxHeartbeats 3200000 in
/-- `compactTensorEquiv_coefficientCongr_trivial` in terms of `chartBaseChange`. -/
theorem compactTensorEquiv_coefficientCongr_chart
    (z w : unramifiedCharacters (normCharacters χ))
    (e : (twistObject χ z A).representation.Equiv (twistObject χ w B).representation)
    (hw : (parameterTransport χ w).val.toMonoidHom = 1) (v : coefficientFiber χ ψ hψ A z) :
    compactTensorEquiv χ hG K hK ψ hψ hψK B w
        (ActualConjugateLeviTensor.coefficientCongr (h₀) (hU₀)
          (DynamicOppositeCanonicalScalar.radical_unimodular ψ hG) e v) =
      chartBaseChange χ K hK ψ hψ z (e.trans (trivialTwistEquiv χ B w hw))
        (compactTensorEquiv χ hG K hK ψ hψ hψK A z v) :=
  compactTensorEquiv_coefficientCongr_trivial χ hG K hK ψ hψ hψK z w e hw v

section Presentation

open ActualCommonLeviCoherence ActualConjugateLeviCoherence

set_option maxHeartbeats 3200000 in
/-- **Representative transport onto a trivial twist in the unitary charts.** Let `e` identify
the twist of `A₁` by the unitary parameter `z` with the twist of `A₂` by a unitary parameter `w`
whose twisting character is trivial. Reading the representative transport along `e` in the
compact charts of a parabolic presentation `P` is `chartBaseChange` along `e` followed by
removal of the trivial twist. -/
theorem unitaryChart_representativeTransport (P : ParabolicPresentation χ K)
    {A₁ A₂ : SmoothRep.{0, u, uV} ℂ (levi χ)}
    (z w : unitaryUnramifiedCharacters (normCharacters χ))
    (e : (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z) A₁).representation.Equiv
      (twistObject χ (ActualCommonLeviV3.unitaryParameter χ w) A₂).representation)
    (hw : (parameterTransport χ (ActualCommonLeviV3.unitaryParameter χ w)).val.toMonoidHom = 1)
    (Y : ActualCommonLeviCoherence.fiber χ A₁ K P z) :
    unitaryChart χ hG A₂ K hK P w (representativeTransport χ hG K P z w e Y) =
      chartBaseChange χ K hK P.cocharacter P.centralizer_eq
        (ActualCommonLeviV3.unitaryParameter χ z)
        (e.trans (trivialTwistEquiv χ A₂ (ActualCommonLeviV3.unitaryParameter χ w) hw))
        (unitaryChart χ hG A₁ K hK P z Y) :=
  compactTensorEquiv_coefficientCongr_chart χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa
    (ActualCommonLeviV3.unitaryParameter χ z) (ActualCommonLeviV3.unitaryParameter χ w) e hw Y

set_option maxHeartbeats 1600000 in
/-- Representative transports compose along composite identifications of twisted inducing
objects. -/
theorem representativeTransport_trans (P : ParabolicPresentation χ K)
    {A₁ A₂ A₃ : SmoothRep.{0, u, uV} ℂ (levi χ)}
    (z₁ z₂ z₃ : unitaryUnramifiedCharacters (normCharacters χ))
    (e₁ : (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z₁) A₁).representation.Equiv
      (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z₂) A₂).representation)
    (e₂ : (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z₂) A₂).representation.Equiv
      (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z₃) A₃).representation)
    (Y : ActualCommonLeviCoherence.fiber χ A₁ K P z₁) :
    representativeTransport χ hG K P z₂ z₃ e₂ (representativeTransport χ hG K P z₁ z₂ e₁ Y) =
      representativeTransport χ hG K P z₁ z₃ (e₁.trans e₂) Y := by
  have hp : ∀ t : CoefficientTensor
      (twistObject χ (ActualCommonLeviV3.unitaryParameter χ z₁) A₁),
      productCoefficientLeviEquiv e₂ (productCoefficientLeviEquiv e₁ t) =
        productCoefficientLeviEquiv (e₁.trans e₂) t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul u l => rfl
    | add a b ha hb =>
      exact ((congrArg (productCoefficientLeviEquiv e₂)
        ((productCoefficientLeviEquiv e₁).toLinearEquiv.map_add a b)).trans
          ((productCoefficientLeviEquiv e₂).toLinearEquiv.map_add _ _)).trans
        ((congrArg₂ (· + ·) ha hb).trans
          ((productCoefficientLeviEquiv (e₁.trans e₂)).toLinearEquiv.map_add a b).symm)
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact (ActualConjugateLeviTensor.coefficientCongr_eval _ _ _ e₂ _ x).trans
    ((congrArg (productCoefficientLeviEquiv e₂)
      (ActualConjugateLeviTensor.coefficientCongr_eval _ _ _ e₁ Y x)).trans (hp _))

end Presentation

end Langlands.Plancherel.ActualCommonLeviCompactTensor
