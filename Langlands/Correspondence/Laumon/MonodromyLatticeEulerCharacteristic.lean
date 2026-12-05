import Langlands.Correspondence.Laumon.LatticeReductionModelInputs
import Langlands.Correspondence.Laumon.PrescribedIntegralLattice
import Langlands.Correspondence.Laumon.ResidueLatticeEtaleModel
import Langlands.AlgebraicGeometry.FiniteResidueMonodromy
import Langlands.Correspondence.Laumon.IntegralLatticeDerived
import Langlands.Correspondence.Laumon.IntegralModelPullback
import Langlands.Correspondence.Laumon.GeometricLatticeEulerCharacteristic

/-!
# Invariance of the compactly supported Euler characteristic under lattice reduction

A prescribed integral monodromy basis gives a free lattice on the universal
cover, with transition entries given by its loop cocycle. Its residue, after
extension to the given finite field, realizes the given finite étale sheaf.
The rational and finite cohomology models then have a common integral complex
on the geometric fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open Langlands.AlgebraicGeometry
open scoped AlgebraicGeometry.ProEtale CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : FiniteIntermediateField ℓ)

private abbrev residueHom : integers ℓ E.1 →+* ResidueFieldCoeff.{u} ℓ E.1 :=
  ULift.ringEquiv.symm.toRingHom.comp (integersResidue ℓ E.1)

private theorem integralResidueCoefficientMap_apply {Λ : Type (u + 1)} [Field Λ] [CharP Λ ℓ]
    (φ : integers ℓ E.1 →+* Λ) (z : integers ℓ E.1) :
    integralResidueCoefficientMap ℓ E φ (residueHom.{u} ℓ E z) = φ z := by
  let e := shrinkRingEquiv.{0, u} ℓ E.1
  have h := DFunLike.congr_fun (integralResidueCoefficientMap_comp ℓ E φ) (e z)
  change integralResidueCoefficientMap ℓ E φ (residueHom.{u} ℓ E (e.symm (e z))) =
    φ (e.symm (e z)) at h
  rw [e.symm_apply_apply] at h
  exact h

private def etaleFieldExtensionSingleIso {K L : Type (u + 1)} [Field K] [Field L]
    {X : Scheme.{u}} (ρ : K →+* L) (B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} K)) :
    (Etale.sheafExtendScalars ρ X).leftDerivedFunctor.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj B).obj ≅
      (DerivedCategory.singleFunctor _ 0).obj ((Etale.sheafExtendScalars ρ X).obj B) := by
  let _ : Algebra K L := ρ.toAlgebra
  have h : ρ.Flat := (RingHom.flat_algebraMap_iff (R := K) (S := L)).2 inferInstance
  let S := Etale.sheafExtendScalars ρ X
  have : PreservesFiniteLimits S := Etale.preservesFiniteLimits_etaleSheafExtendScalars h X
  have : S.PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels S
  let e : S.leftDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj B) ≅
      (DerivedCategory.singleFunctor _ 0).obj (S.obj B) :=
    S.leftDerivedFunctorIsoMapDerivedCategory.app _ ≪≫ (S.mapDerivedCategorySingleFunctor 0).app B
  exact e

set_option maxHeartbeats 400000 in
/-- A monodromy-stable lattice and its prescribed finite reduction have the
same compactly supported Euler characteristic. -/
theorem monodromyLatticeEulerCharacteristic : MonodromyLatticeEulerCharacteristicStatement.{u} := by
  intro k _ _ ℓ _ _ Y _ _ _ _ _ _ _ _ F Ω _ t π _ _ _ _ _ _ E _ n b A hA Λ _ _ φ G hG b₀ hG₀
  let _ : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  let _ : CharP Λ ℓ := charP_integersToFiniteField ℓ E φ
  let E₁ : FiniteIntermediateField ℓ := ⟨E, inferInstance⟩
  let κ := ResidueFieldCoeff.{u} ℓ E₁.1
  let _ : Field κ := ResidueFieldCoeff.field ℓ E₁
  let _ : Finite κ := inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E₁.1)))
  let eπ := PreGaloisCategory.toAutMulEquiv (fiber t) π
  let R (γ : Aut (fiber t)) := A (eπ.symm γ)
  have hR (γ : Aut (fiber t)) : LinearMap.toMatrix b b
      ((universalLisseMonodromy ℓ Y.left Ω).rep t F γ) =
        (R γ).map (IntegralMatrices.integersMap ℓ E₁.1) := by
    have h := hA (eπ.symm γ)
    change LinearMap.toMatrix b b ((universalLisseMonodromy ℓ Y.left Ω).rep t F
      (eπ (eπ.symm γ))) = (R γ).map (IntegralMatrices.integersMap ℓ E₁.1) at h
    rw [eπ.apply_symm_apply] at h
    exact h
  obtain ⟨M, bM, hM, ⟨eM⟩, s, hs, hentries⟩ :=
    exists_integralModel_of_monodromyMatrices ℓ E₁ t F b R hR
  -- The cover is generalized, so that later arguments are syntactically the types
  -- of `bM`, `s` and `hentries` (let-bound covers make the kernel unfold `upperStar`).
  generalize @Scheme.universalCovers Y.left Ω _ _ _
    (IsLocallyNoetherian.quasiSeparatedSpace (X := Y.left)) = U at bM s hs hentries
  have : WeaklyEtale (U.proj t) := U.weaklyEtale_proj t
  have : Surjective (U.proj t) := ⟨U.surjective_proj t⟩
  have : QuasiCompact (U.proj t) := U.quasiCompact_proj t
  obtain ⟨B, hB, ⟨eB⟩⟩ := exists_etale_latticeResidue ℓ E₁ (U.proj t) bM
  let Rκ (γ : Aut (fiber t)) := (R γ).map (residueHom.{u} ℓ E₁)
  have hd (i j : Fin n) (x : (pullback (U.proj t) (U.proj t) : Scheme.{u})) :
      ((⟨integersResidue ℓ E₁.1, continuous_integersResidue ℓ E₁.1⟩ :
        C(integers ℓ E₁.1, integersResidueField ℓ E₁.1)).comp (s i j)) x =
          (Rκ (U.loop t x) j i).down :=
    congrArg (integersResidue ℓ E₁.1) (hs i j x)
  obtain ⟨c, hc⟩ := exists_basis_galoisRep_of_residueTransitions ℓ E₁.1 U t π hB eB
    (extendScalarsCoverBasis (Profinite.padicIntegersRingObjToResidueField.{u} ℓ E₁.1)
      (U.proj t) bM) Rκ _
    (fun i j ↦ residue_latticeTransition_entry ℓ E₁ (U.proj t) bM i j (s i j) (hentries i j)) hd
  let ρ := integralResidueCoefficientMap ℓ E₁ φ
  obtain ⟨hC, c₁, hc₁⟩ := exists_basis_galoisRep_scalarExtension t ρ B π hB c
  have hmatch (g : π) : LinearMap.toMatrix c₁ c₁ (hC.galoisRep t π g) =
      LinearMap.toMatrix b₀ b₀ (hG.galoisRep t π g) := by
    rw [hc₁, hc, hG₀]
    change ((A (eπ.symm (eπ g))).map (residueHom.{u} ℓ E₁)).map ρ = (A g).map φ
    rw [eπ.symm_apply_apply]
    exact Matrix.ext fun i j ↦ integralResidueCoefficientMap_apply ℓ E₁ φ (A g i j)
  let eG := iso_of_galoisRep_matrices_eq t π hC hG c₁ b₀ hmatch
  let T := integralLatticeComplex ℓ E₁ hM
  let K := lisseComplex ℓ Y.left F
  let B₀ := (DerivedCategory.Plus.singleFunctor _ 0).obj B
  let eT := integralLatticeRationalizationIso ℓ E₁ hM F eM
  let eB₀ := integralLatticeEtaleReductionIso ℓ E₁ hM B eB.symm
  let eG₀ := etaleFieldExtensionSingleIso ρ B ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso eG
  let f := Y.hom.geometricFiberProj
  let V := (integralSchemeUpperStar ℓ E₁ f).obj T
  let B' := ((Etale.upperStar (ModuleCat.{u + 1} κ) f).mapDerivedCategoryPlus).obj B₀
  let eK' := (schemeUpperStar ℓ f).mapIso eT.symm ≪≫
    integralSchemeUpperStarRationalizationIso ℓ E₁ f T
  let eB' := integralSchemeUpperStarEtaleReductionIso ℓ E₁ f T B₀ eB₀
  let eG' := etaleModelUpperStarExtendScalarsIso ℓ E₁ f B₀ ρ G eG₀
  exact compactEulerCharacteristic_eq_of_geometricIntegralModel ℓ E₁ Y φ K G
    ⟨V, B', ⟨eK'⟩, ⟨eB'⟩, ⟨eG'⟩⟩

end Langlands.Henniart.Laumon
