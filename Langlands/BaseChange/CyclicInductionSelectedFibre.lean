import Langlands.BaseChange.CyclicInductionFibreOrbitCoefficients
import Langlands.TraceFormula.TwoSidedHeckeIsolation
import Langlands.BaseChange.CyclicInductionMatchingRingEquiv
import Langlands.BaseChange.CyclicInductionGaloisSelectionTest
import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof

/-! # A nonzero selected Hecke fibre -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.Global
open Langlands.TraceFormula
open CuspidalOperatorRealization (IsoClass)
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

universe uI uX

/-- A nonzero summable trace with constant character on each label fibre
has a label fibre with nonzero character and nonzero total coefficient. -/
theorem exists_nonzero_fibre_coefficient {I : Type uI} {X : Type uX} (label : I → X)
    (a t : I → ℂ) {z : ℂ} (h : HasSum (fun i => a i * t i) z) (hz : z ≠ 0)
    (ht : ∀ i j, label i = label j → t i = t j) :
    ∃ i₀, t i₀ ≠ 0 ∧ (∑' i : {i // label i = label i₀}, a i.val) ≠ 0 := by
  let e := Equiv.sigmaFiberEquiv label
  let F (i : I) := a i * t i
  have hσ : Summable (F ∘ e) := e.summable_iff.2 h.summable
  have hex : ∃ l : X, (∑' i : {i // label i = l}, F i.val) ≠ 0 := by
    by_contra hn
    push Not at hn
    have hf (l : X) : HasSum (fun i : {i // label i = l} => F i.val) 0 := by
      rw [← hn l]
      exact (h.summable.subtype _).hasSum
    have hg : HasSum (fun _ : X => (0 : ℂ)) 0 := hasSum_zero
    exact hz (h.unique (e.hasSum_iff.mp (HasSum.sigma_of_hasSum hg hf hσ)))
  obtain ⟨l, hl⟩ := hex
  have hI : Nonempty {i // label i = l} := by
    by_contra hn
    let : IsEmpty {i // label i = l} := not_nonempty_iff.mp hn
    exact hl tsum_empty
  obtain ⟨i₀, hi⟩ := hI.some
  subst l
  have htEq (i : {i // label i = label i₀}) : F i.val = a i.val * t i₀ := by
    exact congrArg (fun x => a i.val * x) (ht i.val i₀ i.property)
  rw [tsum_congr htEq, tsum_mul_right] at hl
  exact ⟨i₀, right_ne_zero_of_mul hl, left_ne_zero_of_mul hl⟩

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] [CompactSpace (AdeleQuotient L)] {r : ℕ}

/-- In a trace expansion for an invariant selecting test, equality of
induced Euler polynomials makes the trace constant on each Hecke fibre.
A nonzero expansion therefore selects a fibre of nonzero total weight. -/
def CyclicInductionSelectedFibreStatement
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ} : Prop :=
  ∀ (I : Type uI) (X : Type uX) (label : I → X)
    (T : I → CuspidalOperatorRealization L r)
    (P : ∀ i, CuspidalSpectralPresentation.{0, 0} (T i))
    (a t : I → ℂ) (z : ℂ),
    (∀ i j, label i = label j → SameInducedEulerPolynomials (K := K) (P i) (P j)) →
    (∀ i j (s : L ≃ₐ[K] L), (T i).isoClass.IsGaloisConjugate s (T j).isoClass → t i = t j) →
    HasSum (fun i => a i * t i) z → z ≠ 0 →
    ∃ i₀, t i₀ ≠ 0 ∧ (∑' i : {i // label i = label i₀}, a i.val) ≠ 0

/-- Apply recovery to the trace constancy condition for an induced Euler fibre. -/
theorem cyclicInductionSelectedFibre : CyclicInductionSelectedFibreStatement (K := K) (L := L) (r := r) := by
  intro I X label T P a t z hEuler hConj h hz
  refine exists_nonzero_fibre_coefficient label a t h hz fun i j hij => ?_
  obtain ⟨s, hs⟩ := inducedEulerCuspidalFiber K L (T i) (T j) (P i) (P j) (hEuler i j hij)
  exact hConj i j s hs


section Reference

open Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped TensorProduct FiniteExtension

universe u v uV

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]

private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions L n) := Submodule.addCommGroup _
private local instance (L : Type) [Field L] [NumberField L] (n : ℕ) :
    AddCommGroup (AutomorphicForms L n) := Submodule.addCommGroup _
private local instance {L : Type} [Field L] [NumberField L] {r : ℕ} {w : FinitePlace L}
    (Q : LocalRealization L r w) : AddCommGroup Q.Space := Submodule.addCommGroup _

variable (p : FinitePlace K) (w : FinitePlacesAbove L p) (hw : ∀ q : FinitePlacesAbove L p, q = w)
  (ψ : p.adicCompletion K ⊗[K] L ≃+* E)

private local instance : w.1.asIdeal.LiesOver p.asIdeal := w.2

set_option hygiene false in local notation "θ" => ψ.symm.trans (tensorUniqueCompletion p w hw).toRingEquiv

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4000 in
/-- The automorphism selected in the local model determines a global
conjugate whose component at the distinguished place is a unitary
unramified twist of the prescribed representation. -/
theorem cyclicInductionFibreReferenceOfConjugateTwist {d : ℕ}
    (σ : L ≃ₐ[K] L) (σ₀ : E ≃ₐ[F] E) (hσ₀ : IsCyclicAlgebra σ₀ d)
    (hψ : ∀ y : p.adicCompletion K ⊗[K] L,
      ψ (Algebra.TensorProduct.congr (AlgEquiv.refl : p.adicCompletion K ≃ₐ[K] _) σ y) = σ₀ (ψ y))
    (hθ : Continuous θ) (hθ' : Continuous (θ).symm)
    (R : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} R)
    (hR : HasUnitaryCentralCharacter R) (hP : (P.localComponent w.1).IsIrreducible)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GeneralLinear (r + 1) E) V)
    (s : E ≃ₐ[F] E)
    (hs : IsUnitaryUnramifiedDeterminantTwist
      ((presentationComponentVia P w.1 θ).comp
        (TwistedVanDijk.entrywiseContinuousAut s (r + 1)).symm.toMonoidHom) τ) :
    ∃ (U : CuspidalOperatorRealization L r) (Q : CuspidalSpectralPresentation.{0, 0} U)
      (g : L ≃ₐ[K] L),
      R.isoClass.IsGaloisConjugate g U.isoClass ∧ HasUnitaryCentralCharacter U ∧
      HasIrreducibleAdmissibleComponents Q ∧
      ∃ η : (w.1.adicCompletion L)ˣ →* ℂˣ,
        (∀ z : (w.1.adicCompletion L)ˣ, Valued.v (z : w.1.adicCompletion L) = 1 → η z = 1) ∧
        (∀ z, ‖(η z : ℂ)‖ = 1) ∧
        Nonempty ((twist (η.comp GeneralLinear.determinant)
          (τ.comp (Matrix.GeneralLinearGroup.map (θ).symm.toRingHom))).Equiv
          (Q.localComponent w.1).representation) := by
  obtain ⟨k, hk⟩ := AuxiliaryTransfer.exists_pow_eq hσ₀ s⁻¹
  let g : L ≃ₐ[K] L := (σ ^ k)⁻¹
  let U := R.arithmeticComap g.toRingEquiv.symm
  have hConj : R.isoClass.IsGaloisConjugate g U.isoClass := IsoClass.isGaloisConjugate_galoisConj _ _
  obtain ⟨Q, hQ⟩ := DiscreteHeckeIsolation.exists_presentation_hasIrreducibleAdmissibleComponents.{0} U
  obtain ⟨e⟩ := nonempty_presentationComponentVia_equiv_of_inversePower p w hw σ σ₀ ψ hψ k P Q hP
    (hQ w.1).1 hConj
  have hU : HasUnitaryCentralCharacter U := by
    obtain ⟨χ, hχ, hRχ⟩ := hR
    obtain ⟨ha, hb⟩ := R.arithmeticComap_unitaryCentralCharacter g.toRingEquiv.symm χ hχ hRχ
    exact ⟨HeckeCharacter.comap g.toRingEquiv.symm χ, ha, hb⟩
  change IsUnitaryUnramifiedDeterminantTwist ((presentationComponentVia P w.1 θ).comp
      (Matrix.GeneralLinearGroup.map (s⁻¹ : E ≃ₐ[F] E).toRingHom)) τ at hs
  rw [hk] at hs
  obtain ⟨η, hη, hηu, ⟨et⟩⟩ := hs
  let η' := η.comp (Units.map (θ).symm.toMonoidHom)
  let D := w.1.adicCompletion L
  let : ValuativeRel D := (CompletionPadic.topologicalData w.1).valuativeRel
  have : IsNonarchimedeanLocalField D := (CompletionPadic.topologicalData w.1).localField
  refine ⟨U, Q, g, hConj, hU, hQ, η', ?_, fun _ => hηu _, ?_⟩
  · intro z hz
    apply hη (Units.map (θ).symm z)
    apply Units.ext
    apply NNReal.eq
    rw [Plancherel.fieldNormUnits_val]
    change LocalField.residueNormalizedAbsoluteValue E ((θ).symm (z : D)) = 1
    rw [residueNormalizedAbsoluteValue_ringEquiv (θ).symm hθ' hθ]
    apply AuxiliaryTransfer.residueNormalizedAbsoluteValue_eq_one
    let V := ValuativeRel.valuation D
    apply le_antisymm
    · change V (z : D) ≤ 1
      rw [← map_one V, ← V.vle_iff_le, CompletionPadic.topologicalData_vle, hz, map_one]
    · change 1 ≤ V (z : D)
      rw [← map_one V, ← V.vle_iff_le, CompletionPadic.topologicalData_vle, hz, map_one]
  · let et' := et.trans e
    refine ⟨Representation.Equiv.mk et'.toLinearEquiv fun x => ?_⟩
    let y := Matrix.GeneralLinearGroup.map (θ).symm.toRingHom x
    have hx : Matrix.GeneralLinearGroup.map (θ).toRingHom y = x := by
      apply Units.ext
      apply Matrix.ext
      intro i j
      exact (θ).apply_symm_apply _
    have he := et'.isIntertwining' y
    change et'.toLinearEquiv.toLinearMap.comp (twist (η.comp GeneralLinear.determinant) τ y) =
      (Q.localComponent w.1).representation (Matrix.GeneralLinearGroup.map (θ).toRingHom y) ∘ₗ
        et'.toLinearEquiv.toLinearMap at he
    rw [hx] at he
    have hd : GeneralLinear.determinant y = Units.map (θ).symm (GeneralLinear.determinant x) :=
      Matrix.GeneralLinearGroup.map_det _ _
    change et'.toLinearEquiv.toLinearMap.comp ((η (GeneralLinear.determinant y) : ℂ) • τ y) = _ at he
    change et'.toLinearEquiv.toLinearMap.comp ((η (Units.map (θ).symm (GeneralLinear.determinant x)) : ℂ) • τ y) = _
    rw [← hd]
    exact he

end Reference

end Langlands.BaseChange
