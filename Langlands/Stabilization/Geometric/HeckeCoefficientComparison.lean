import Langlands.Stabilization.Geometric.CentralCharacterConvention
import Langlands.Stabilization.Geometric.OrbitalNormalizations
import Langlands.Stabilization.Geometric.UnipotentCoefficientExtraction
import Langlands.Stabilization.Geometric.UnipotentComparison

/-! # The geometric coefficient comparison on Hecke tests at equal place sets -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests GlobalCentralTorus.UnramifiedProduct

/-- Finite visibility and independence for the translated unipotent expansions
on Hecke tests, followed by the coefficient consequences of (9.3) and (9.4).
The stable measure and basis conventions are needed only in the quasi-split case. -/
def HeckeCoefficientComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} (ζ : Z.Character) (S : Finset (Place F))
    (harch : ∀ w : InfinitePlace F, Sum.inl w ∈ S)
    (hZ : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (K : ArchCompact Z S)
    (Q : GlobalCentre G) (q : FinitePlace F), Sum.inr q ∈ S → ζ.TrivialOnBoundedOutside S →
    let T := hecke ζ S harch hZ K
    let hT := hecke_translationInvariant ζ S harch hZ K Q
    ∀ (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D),
    (G.toMultipleGroup.IsQuasiSplit → D.RegularNormalization) →
    (G.toMultipleGroup.IsQuasiSplit → D.RegularStableBasis) →
    let τ := Q.classTranslate T hT
    let I := emptyIndexed D
    let u₀ := emptyUnit D
    let E := fun (z : Q.BoundedQuotient Z S) (f : T.space) =>
      I.translateEndoscopicUnipotentForm C Q hT C u₀ z f -
        I.translateUnipotentForm C Q hT u₀ z f
    let B := fun h (z : Q.BoundedQuotient Z S) (f : T.space) =>
      I.translateStableUnipotentForm C Q hT C h u₀ z f
    (∀ f : T.space, (Function.support fun z => E z f).Finite) ∧
    LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥C.ΓEunip =>
      fun f : ↥T.adm => D.invariant x.2.val (τ x.1 f.val)) ∧
    (∀ h, (∀ f : T.space, (Function.support fun z => B h z f).Finite) ∧
      LinearIndependent ℂ (fun x : Q.BoundedQuotient Z S × ↥(C.ΔEunip \ C.Δunip) =>
        fun f : ↥(T.adm ⊓ D.stablyNull) => D.endoscopic x.2.val (τ x.1 f.val))) ∧
    (C.EllipticInputs → (∀ f ∈ T.adm, (∑ᶠ z, E z f) = 0) →
      (∀ h, ∀ f ∈ T.adm ⊓ D.stablyNull, (∑ᶠ z, B h z f) = 0) →
      C.UnipotentComparison ∧ ∀ J : D.CentralJordan Q hT,
        C.InvariantDescent J → (∀ h, C.StableDescent J h) → C.EllipticComparison)

/-- Assembly from the character convention, geometric reindexing and the
coefficient extraction theorem for test spaces admitting stable cutoffs. -/
theorem heckeCoefficientComparison_of
    (hχ : CentralCharacterConventionStatement.{u})
    (hgeom : ∀ (F : Type u) [Field F] [NumberField F] (G : GlobalKGroup F)
      (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (Q : GlobalCentre G) (z : Q.boundedOutside S) (δ : ζ.RegularStableClass S),
      RegularOrbitTranslationStatement F G Z ζ S Q z δ)
    (hextract : ∀ (F : Type u) [Field F] [NumberField F] [DecidableEq (Place F)]
      (G : GlobalKGroup F) (Z : GlobalCentralTorus G) (ζ : Z.Character) (S : Finset (Place F))
      (T : GeometricTests ζ S) (D : DistributionBasis ζ S T) (C : CoefficientFamilies.{u,v,w,r} D)
      (Q : GlobalCentre G) (hT : Q.TranslationInvariant Z S T.space)
      (hζ : Q.TrivialOnTorusKernel Z S ζ) (q : FinitePlace F) (hq : Sum.inr q ∈ S)
      (hcompact : T.CompactModTorus) (hcut : T.StableCutoffs ⟨Sum.inr q, hq⟩),
      UnipotentCoefficientExtractionStatement F G Z ζ S T D C Q hT hζ q hq hcompact hcut) :
    HeckeCoefficientComparisonStatement.{u,v,w,r} := by
  intro F _ _ _ G Z ζ S harch hZ K Q q hq hζ T hT D C N R τ I u₀ E B
  obtain ⟨_, _, hfinite, hind, hcoeff, hstable⟩ :=
    hextract F G Z ζ S T D C Q hT (hχ Q Z ζ S hζ) q hq
      (hecke_compactModTorus ζ S harch hZ K) (hecke_stableCutoffs ζ S harch hZ K q hq)
  have hτ (h : G.toMultipleGroup.IsQuasiSplit) :
      ∀ z, ∀ f ∈ D.stablyNull, τ z f ∈ D.stablyNull :=
    D.classTranslate_mem_stablyNull (N h).kernel Q hT
      ((N h).compatible Q hT (hgeom F G Z ζ S Q))
  have hB (h : G.toMultipleGroup.IsQuasiSplit) :=
    (hstable h).2.2 ((N h).stableSpan (R h))
      (D.stableOrbitalKernels_of_regular (N h).kernel ⟨Sum.inr q, hq⟩)
  refine ⟨hfinite, hind, fun h => ⟨(hstable h).2.1, (hB h).1 (hτ h)⟩, ?_⟩
  intro hC hE hS
  have hu : C.UnipotentComparison := ⟨hcoeff hC hE, fun h => (hB h).2 (hS h)⟩
  exact ⟨hu, fun _ hI hs => hu.ellipticComparison hC hI hs hτ⟩

end Langlands.Stabilization.Geometric
