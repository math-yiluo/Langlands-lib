import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.CentralCoverIntertwiningConjugateCompact
import Langlands.Covering.CentralCoverTorusRightTranslation
import Langlands.Global.AdelicEisensteinFamilyCompactChange

/-! # Transport of covering torus continuations at conjugate compacts -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

set_option autoImplicit false

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} {r : ParabolicRootPresentation p l a}
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  {hA : IsSplitTorus A.toGrp} {hT : IsSplitTorus r.data.T.toGrp}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) {N d : ℕ}
  {rho : MatrixRepresentation G (Fin N)} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  {hcalc : AdelicDifferentialCommutator F G hsmooth}

/-- Continuations at an inverse-conjugate Iwasawa compact give continuations
at the original compact on the same domain. -/
def CoverTorusIntertwiningCompactConjugationStatement
    (iU : U ⟶ P) (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (rho : MatrixRepresentation G (Fin N)) (hcalc : AdelicDifferentialCommutator F G hsmooth) : Prop :=
  IsConnectedReductive G → IsFiniteCentralCovering π →
    ∀ (jU : parabolicUnipotentImage F p iU →* E) (H : Subgroup E) (χ : H →* ℂˣ),
      IsCoverTorusInducingCharacter π p l σ H χ →
      ∀ (D : Set (ComplexCharacterParameter F P)) (b : E),
        let Γ := parabolicCoverSubgroup σ iU l jU
        let hL := hK.conjInv (π b)
        CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hL rho hsmooth hcalc H χ
            (coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hL H χ) D →
          CoverTorusIntertwiningContinuationOn iU l r hA hT π σ hK rho hsmooth hcalc H χ
            (coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ) D

set_option maxHeartbeats 600000 in
theorem coverTorusIntertwiningCompactConjugation :
    CoverTorusIntertwiningCompactConjugationStatement (π := π) (σ := σ) hK iU r hA hT rho hcalc := by
  intro hG hπ jU H χ hχ D b Γ hL hcont Q M' V A' _ _ _ q _ iV l' _ a' r' _ _ _
    hA' hT' pr w c hV hmul hpr hw jV hjV hQ H' χ' hχ' x hH hχχ'
  let hLQ := hQ.conjInv (π b)
  obtain ⟨ML, hML⟩ := hcont Q M' V A' q iV l' a' r' hA' hT' pr w c hV hmul hpr hw jV hjV hLQ
    H' χ' hχ' hH hχχ'
  let ℓP : ComplexCharacterParameter F P →ₗ[ℂ] ℂ := -complexParameterPairingAt (hL.height (π b))
  let ℓQ : ComplexCharacterParameter F P →ₗ[ℂ] ℂ :=
    (complexParameterPairingAt (hLQ.height (π b))).comp (weylParameter l c pr)
  let translate (φ : E → ℂ) : E → ℂ := fun e => φ (e * b⁻¹)
  refine ⟨fun φ lam e => Complex.exp ((ℓP + ℓQ) lam) * ML (translate φ) lam (e * b), ?_⟩
  intro f hf
  have hfL : translate f ∈ coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hL H χ := by
    refine ⟨?_, hf.2.rightTranslate_conjInv b⟩
    simpa only [one_mul, translate] using
      coverSmoothTorusRightTranslation hcalc hK hL
        hG hπ Γ H χ hχ.le_parabolicRange f hf.1 b⁻¹ 1
  obtain ⟨⟨hmer, R, hR⟩, hsmoothM⟩ := hML (translate f) hfL
  refine ⟨⟨fun e => ?_, R, fun lam hlam => ?_⟩, fun lam hlam => ?_⟩
  · simpa only [mul_comm] using (hmer (e * b)).mul_exp (ℓP + ℓQ)
  · funext e
    change Complex.exp ((ℓP + ℓQ) lam) * ML (translate f) lam (e * b) = _
    rw [hR lam hlam]
    have hfactor :
        Complex.exp ((ℓP + ℓQ) lam) =
          hL.heightPower (-lam) (π b) * hLQ.heightPower (weylParameter l c pr lam) (π b) := by
      rw [LinearMap.add_apply, Complex.exp_add]
      simp only [ℓP, ℓQ, LinearMap.neg_apply, LinearMap.comp_apply, IsIwasawaCompact.heightPower,
        complexParameterPairingAt, LinearMap.coe_mk, AddHom.coe_mk, map_neg]
    rw [hfactor]
    exact (coverIntertwiningConjugateCompact hK hQ π σ iU l iV jV c pr w b f lam e).symm
  · exact coverSmoothTorusRightTranslation hcalc hLQ hQ hG hπ
      (parabolicCoverSubgroup σ iV l' jV) H' χ' hχ'.le_parabolicRange
      (ML (translate f) lam) (hsmoothM lam hlam) b (Complex.exp ((ℓP + ℓQ) lam))

end Langlands.Covering.CentralCover
