import Langlands.Automorphic.GroupSchemeCanonicalFullAEL2ContinuousCuspidalityStatement
import Langlands.Automorphic.GroupSchemeFullAEL2ContinuousCuspidality
import Langlands.Automorphic.GroupSchemeInvariantFormsComparison
import Langlands.Global.AdelicInducedInnerProductIntegrable

/-! # Transport of continuous cuspidality to the canonical quotient -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RestrictionSplitCentre

open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open AdelicGroupPoints InfiniteAdelicGroupPoints PositiveRealTorus

/-- Transport the class to the positive quotient and apply pointwise cuspidality there. -/
theorem groupSchemeCanonicalFullAEL2ContinuousCuspidality :
    GroupSchemeCanonicalFullAEL2ContinuousCuspidalityStatement := by
  classical
  intro F _ _ G _ _ hPD hG f hcent v hv
  let T := canonicalTorus F G
  let i := canonicalComponent F G
  have hs : IsSplitComponent i := isSplitComponent_canonicalComponent F G
  obtain ⟨I, _, ⟨e⟩⟩ := hs.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let := canonical_finiteIndex F G hG
  let hi := canonical_characterRestrict_injective F G centralSplitTorusCharacter hG
  let hc := hs.1.2
  let Γ := positiveRationalSubgroup F G T i
  let Q := PositiveRationalQuotient F G T i
  let dq := positiveRationalQuotientHaarMeasure F G T i
  let φ := evaluate F G f
  have hφ : IsLeftInvariantUnder F G Γ φ := by
    intro x hx g
    obtain ⟨a, q, rfl⟩ := (mem_positiveRationalSubgroup_iff F G T i hi I e hc x).mp hx
    change evaluate F G f ((positivePointMap F G T i a * rational F G q) * g) =
      evaluate F G f g
    rw [mul_assoc, hcent _ ((canonicalSubgroup_eq_imageSubgroup F G).symm ▸
      (show positivePointMap F G T i a ∈ imageSubgroup F T G i from ⟨a.val, a.property, rfl⟩))]
    exact f.val.property q g
  let ψ : C(Q, ℂ) :=
    ⟨LeftCosetSpace.lift Γ φ (fun r => hφ r r.property), f.property.quotient_lift _⟩
  let eqQ := positiveToCanonicalQuotient hs
  have hΓ : canonicalRationalSubgroup F G = Γ := by
    change canonicalSubgroup F G ⊔ AdelicGroupPoints.rationalSubgroup F G = _
    rw [canonicalSubgroup_eq_imageSubgroup]
    rfl
  have hφ' : IsLeftInvariantUnder F G (canonicalRationalSubgroup F G) φ := hΓ.symm ▸ hφ
  have hψ (q : Q) : φ (eqQ q).out = ψ q := by
    obtain ⟨g, rfl⟩ := LeftCosetSpace.mk_surjective Γ q
    change φ ((quotientMeasurableEquiv F G (canonicalSubgroup_eq_imageSubgroup F G))
      (LeftCosetSpace.mk Γ g)).out = φ g
    rw [quotientMeasurableEquiv_mk, LeftCosetSpace.out_mk_of_invariant _ φ hφ']
  let w := (canonicalL2Equiv F G).symm v
  have hcomp : (w : Q → ℂ) =ᵐ[dq] (fun q => v (eqQ q)) :=
    coeFn_quotientL2Equiv_symm F G (canonicalSubgroup_eq_imageSubgroup F G) v
  have hw : (w : Q → ℂ) =ᵐ[dq] ψ :=
    hcomp.trans (((measurePreserving_positiveToCanonicalQuotient hs).quasiMeasurePreserving.ae_eq_comp
      hv).trans (ae_of_all _ hψ))
  have hpull : positiveQuotientContinuousPullback F G T i ψ = f := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  rw [mem_canonicalFullAEL2CuspidalSubmodule_iff]
  have h := groupSchemeFullAEL2ContinuousCuspidality F G hPD hG T i hi I e hc ψ w hw
  rw [hpull] at h
  exact h

section Representatives

variable (F : Type) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive G)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G)) {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hKinf : Langlands.CompactIwasawa.IsMaximalCompact Kinf)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- A cuspidal class belongs to the classical image exactly when it has a scalar automorphic
representative invariant under the canonical split centre. -/
theorem mem_canonicalCuspidalFormL2Image_iff_representative
    (v : Lp ℂ 2 (canonicalMeasure F G))
    (hv : v ∈ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter hPD hG) :
    v ∈ canonicalCuspidalFormL2Image F G centralSplitTorusCharacter Kinf rho hsmooth hcalc
      hPD hG hrho hKinf hN ↔
    ∃ φ : AdelicGroupPoints F G → ℂ,
      IsAutomorphicFunctionOn F G hsmooth hcalc (AdelicGroupPoints.rationalSubgroup F G)
        Kinf rho φ ∧
      IsLeftInvariantUnder F G (canonicalSubgroup F G) φ ∧
      (v : CanonicalQuotient F G → ℂ) =ᵐ[canonicalMeasure F G] (fun y => φ y.out) := by
  let dq := canonicalMeasure F G
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  let Γ := canonicalRationalSubgroup F G
  change (v ∈ quotientCuspidalFormL2Image F G Kinf rho hsmooth hcalc hPD hG hrho hKinf hN
    dq hInv) ↔ _
  rw [mem_quotientCuspidalFormL2Image]
  constructor
  · rintro ⟨qf, rfl⟩
    obtain ⟨f, hf⟩ := qf.property.1
    let φ := evaluate F G f.val.val
    have hAuto := ((mem_adelicCuspidalSubrepresentation F G Kinf rho hsmooth hcalc
      hPD hG hrho hKinf hN f.val).mp f.property).1
    have hpull (g : AdelicGroupPoints F G) : φ g = qf.val (LeftCosetSpace.mk Γ g) := by
      exact congrArg (fun a : ContinuousRationalFunctions F G => evaluate F G a g) hf
    refine ⟨φ, (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho Kinf f.val).mpr
      hAuto, ?_, ?_⟩
    · intro a ha g
      rw [hpull, hpull]
      exact congrArg qf.val (LeftCosetSpace.mk_subgroup_mul Γ
        ⟨a, (show canonicalSubgroup F G ≤ Γ from le_sup_left) ha⟩ g)
    · refine (coeFn_quotientCuspidalFormL2ToLp F G Kinf rho hsmooth hcalc hPD hG hrho hKinf
        hN dq hInv qf).trans (ae_of_all _ fun q => ?_)
      change qf.val q = φ q.out
      rw [hpull, show LeftCosetSpace.mk Γ q.out = q from Quotient.out_eq q]
  · rintro ⟨φ, hφ, hcent, hEq⟩
    let f := ofRationalSmoothFunction F G φ hφ.1 hφ.2.1
    have hAuto := (isAutomorphicFunctionOn_evaluate_iff F G hsmooth hcalc rho Kinf f).mp hφ
    have hCusp :=
      (groupSchemeCanonicalFullAEL2ContinuousCuspidality F G hPD hG f.val hcent v hEq).mp hv
    let cusp : AdelicCuspidalForms F G Kinf rho hsmooth hcalc hPD hG hrho hKinf hN :=
      ⟨f, (mem_adelicCuspidalSubrepresentation F G Kinf rho hsmooth hcalc hPD hG hrho hKinf
        hN f).mpr ⟨hAuto, (mem_normalizedParabolicCuspidalSubrepresentation_iff
          F G hPD hG f.val).mp hCusp⟩⟩
    have hΓ : IsLeftInvariantUnder F G Γ φ :=
      LeftCosetSpace.invariant_sup (canonicalSubgroup F G) φ hcent hφ.1
    let qf : C(CanonicalQuotient F G, ℂ) :=
      ⟨LeftCosetSpace.lift Γ φ (fun a => hΓ a a.property), hφ.2.1.1.quotient_lift _⟩
    have hq (q : CanonicalQuotient F G) : qf q = φ q.out := by
      have hmk : LeftCosetSpace.mk Γ q.out = q := Quotient.out_eq q
      calc
        qf q = qf (LeftCosetSpace.mk Γ q.out) := congrArg qf hmk.symm
        _ = φ q.out := rfl
    have hLpEq : (v : CanonicalQuotient F G → ℂ) =ᵐ[dq] qf :=
      hEq.trans (ae_of_all _ fun q => (hq q).symm)
    have hMemLp : MemLp qf 2 dq := (memLp_congr_ae hLpEq).mp (Lp.memLp v)
    have hPullback : adelicCuspidalToContinuous F G Kinf rho hsmooth hcalc
        hPD hG hrho hKinf hN cusp =
      quotientContinuousPullback F G (canonicalRestrictionTorus F G)
        (canonicalRestrictionComponent F G) qf := by
      apply Subtype.ext
      apply Subtype.ext
      rfl
    let rep : QuotientCuspidalFormL2Functions F G Kinf rho hsmooth hcalc
        hPD hG hrho hKinf hN dq hInv :=
      ⟨qf, (mem_quotientCuspidalFormL2Subrepresentation F G Kinf rho hsmooth hcalc
        hPD hG hrho hKinf hN dq hInv qf).mpr ⟨⟨cusp, hPullback⟩, hMemLp⟩⟩
    exact ⟨rep, Lp.ext ((coeFn_quotientCuspidalFormL2ToLp F G Kinf rho hsmooth hcalc
      hPD hG hrho hKinf hN dq hInv rep).trans hLpEq.symm)⟩

end Representatives

end Langlands.Global.RestrictionSplitCentre
