import Langlands.Endoscopy.Nonstandard.UnitRealizationSteps
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.Reductive.GaloisPinningBaseChange
import Langlands.GroupScheme.SimplyConnected.TrivialStarInnerTwist

/-! # Inertia acts trivially on a pinned group with a reductive integral model -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization

open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.Endoscopy.Weighted

section RootPairingAut

variable {ι ι₂ R M N M₂ N₂ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂]
  [Module R N₂]

/-- An automorphism of a root pairing fixing every weight is trivial. -/
theorem rootPairingAut_eq_one_of_weightMap {P : RootPairing ι R M N} (g : P.Aut)
    (h : ∀ m, g.toHom.weightMap m = m) : g = 1 := by
  refine RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext fun m => ?_)
  simpa using h m

/-- An automorphism `g` with `e ∘ g = e` for an equivalence `e` is trivial. -/
theorem rootPairingAut_eq_one_of_comp_eq_self {P : RootPairing ι R M N}
    {Q : RootPairing ι₂ R M₂ N₂} (e : RootPairing.Equiv P Q) (g : P.Aut)
    (h : RootPairing.Equiv.comp e g = e) : g = 1 := by
  refine rootPairingAut_eq_one_of_weightMap g fun m => e.bijective_weightMap.1 ?_
  have := congrArg (fun f : RootPairing.Equiv P Q => f.toHom.weightMap m) h
  simpa using this

end RootPairingAut

set_option maxHeartbeats 1000000 in
/-- **Inertia acts trivially.** Let `A` be a pinned group over a nonarchimedean local field
`F` of characteristic zero whose chosen chamber is rational, and suppose `A.group` has a
reductive integral model over `𝒪[F]`. After identifying `K` with the separable closure of
`F`, every element of the inertia group acts trivially on the root datum of the pinning. -/
theorem modelInertia {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
    [IsAlgClosure F K] (A : DiagramPinned F K) (hA : A.RationalChamber)
    (M : IntegralModel ↥𝒪[F] F A.group) (hM : IsReductive M.group)
    (φ : SeparableClosure F ≃ₐ[F] K) (τ : Gal(SeparableClosure F/F))
    (hτ : τ ∈ separableInertia F) :
    A.pin.galoisAction ((φ.symm.trans τ).trans φ) = 1 := by
  classical
  have hG : IsConnectedReductive A.group :=
    (hM.isConnectedReductive_algebraMap F).of_iso M.genericIso.symm
  have hSpecial := hM.isConnectedReductive_algebraMap 𝓀[F]
  obtain ⟨T, i, hT, -, hmax, -⟩ := M.exists_isMaximalSplitTorus_baseChangeUnramified hG hSpecial
  let E := ↥(inertiaFixedField F)
  let : Algebra E K := (φ.toAlgHom.toRingHom.comp (algebraMap E (SeparableClosure F))).toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap F K x = φ (algebraMap E (SeparableClosure F) (algebraMap F E x))
    rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes]
  let σ₀ : K ≃ₐ[F] K := (φ.symm.trans τ).trans φ
  let σ : K ≃ₐ[E] K :=
    { σ₀.toRingEquiv with
      commutes' := fun x => by
        change φ (τ (φ.symm (φ (x : SeparableClosure F)))) = φ (x : SeparableClosure F)
        rw [AlgEquiv.symm_apply_apply, (mem_inertiaFixedField_iff F x).1 x.2 τ hτ] }
  have hσ : σ.restrictScalars F = σ₀ := by
    ext x
    rfl
  -- The split torus of the unramified model, over `E`, and over `K`.
  let TE := (CommGroupScheme.baseChange (Spec.algebraMap (fixedFieldIntegers F) E)).obj T
  have hTE : IsSplitTorus TE.toGrp := hT.baseChange (Spec.algebraMap (fixedFieldIntegers F) E)
  have hsplit : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap E K)).obj TE).toGrp :=
    hTE.baseChange (algebraBaseMap E K)
  have hGE : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap F E)).obj A.group) :=
    connectedReductiveFieldExtensionStatement F E A.group hG
  let d' : GaloisPinningData E K ((GroupScheme.baseChange (algebraBaseMap F E)).obj A.group) :=
    GaloisPinningData.ofSplittingField hGE TE (M.baseChangeUnramified.genericTorusMap T i)
      hmax K hsplit
  -- The Galois action of `σ` through the split torus is trivial.
  have hgal' : d'.galoisAction σ = 1 :=
    rootPairingAut_eq_one_of_weightMap _ fun χ => by
      rw [StarActionIndependence.galoisAction_weightMap_apply]
      exact TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus TE hTE σ χ
  have hstar' : d'.starAction σ = 1 := by
    change d'.toSplitPinning.basedRootDatumProjection (d'.galoisAction σ) = 1
    rw [hgal', map_one]
  -- Independence of the pinning data.
  obtain ⟨-, -, e, -, -, -, he⟩ :=
    StarActionIndependence.starActionIndependence E K _ (A.pin.baseChange E) d'
  have h₁ : RootPairing.Equiv.comp (d'.starAction σ).val e = e := by
    rw [hstar']
    exact RootPairing.Equiv.comp_id _ _ e
  have hbase : (A.pin.baseChange E).starAction σ = 1 :=
    Subtype.ext (rootPairingAut_eq_one_of_comp_eq_self e _ ((he σ).trans h₁))
  -- Transport to `A.pin` along the base change of the pinning data.
  have h₂ : RootPairing.Equiv.comp ((A.pin.baseChange E).starAction σ).val
      (A.pin.baseChangeRootDatumEquiv E) = A.pin.baseChangeRootDatumEquiv E := by
    rw [hbase]
    exact RootPairing.Equiv.comp_id _ _ _
  have hA' : A.pin.starAction (σ.restrictScalars F) = 1 :=
    Subtype.ext (rootPairingAut_eq_one_of_comp_eq_self _ _
      ((A.pin.baseChangeRootDatumEquiv_comp_starAction E σ).trans h₂))
  rw [hσ] at hA'
  rw [hA]
  exact congrArg Subtype.val hA'

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization
