import Langlands.Stabilization.Spectral.InducingSources
import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.GroupScheme.Rational.ParabolicRootPresentationProof
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicIwasawaCompatibleMeasureProof
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof

/-! # Constructing sources with a common compact subgroup -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

open Langlands.Global.RestrictionSplitCentre

set_option maxHeartbeats 3800000

section

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (D : InductionData F G)

local notation "R" => CommRingCat.of F

omit [NumberField F] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] in
private theorem factor_mono {P : GroupScheme (Spec R)} {A : CommGroupScheme (Spec R)}
    {p : P ⟶ G} {l : M ⟶ P} {a : A.toGrp ⟶ M}
    (r : ParabolicRootPresentation p l a) :
    Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := by
  have hcomp : Mono ((CommGroupScheme.groupHom r.data.f).hom.hom.left ≫
      r.data.i.hom.hom.left) := by
    change Mono (CommGroupScheme.groupHom r.data.f ≫ r.data.i).hom.hom.left
    rw [r.isCompatible.factor_comp]
    have := r.isCompatible.splitComponent.isCentralSplitTorus.1.mono
    have := r.isCompatible.levi.isClosedSubgroup.mono
    have := r.isCompatible.parabolic.isClosedSubgroup.mono
    change Mono (a.hom.hom.left ≫ l.hom.hom.left ≫ p.hom.hom.left)
    infer_instance
  exact mono_of_mono (CommGroupScheme.groupHom r.data.f).hom.hom.left r.data.i.hom.hom.left

/-- An inducing parabolic with Levi `M` from a presented parabolic, with the
Iwasawa-compatible measure and the cutoff chosen. -/
def inducingSource {P U : GroupScheme (Spec R)} {A : CommGroupScheme (Spec R)}
    [IsAffine P.X.left] [IsAffine U.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P)
    [IsClosedImmersion (iU ≫ p).hom.hom.left] (l : M ⟶ P) (π : P ⟶ M)
    (hπ : l ≫ π = 𝟙 M) (hUR : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (a : A.toGrp ⟶ M) (r : ParabolicRootPresentation p l a)
    (hK : IsIwasawaCompact p D.K) {n : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) :
    InducingParabolic D M :=
  haveI : Mono r.data.i.hom.hom.left := r.isCompatible.maximalSplit.isSplitSubtorus.2.mono
  haveI : Fintype (relativeWeylGroup r.data.i) := @Fintype.ofFinite _
    (D.hG.finite_relativeWeylGroup _ r.isCompatible.maximalSplit)
  haveI : Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left := factor_mono r
  haveI : LocallyOfFiniteType P.X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (j := p) ‹IsClosedImmersion p.hom.hom.left›
  have hμ := iwasawaCompatibleMeasureExistence F G P M U A p iU l a r
    D.hG hUR D.K hK D.hmax
  { P := P, U := U, A := A, p := p, iU := iU, l := l, π := π, hπ := hπ, hUR := hUR
    hMul := r.isIso_subgroupMultiplication D.hG hUR
    a := a, r := r
    hA := r.isCompatible.splitComponent.isCentralSplitTorus.1.1
    hT := r.isCompatible.maximalSplit.isSplitSubtorus.1
    hK := hK
    μM := hμ.choose
    haar := hμ.choose_spec.1
    hμM := hμ.choose_spec.2
    n := n, e := e
    β := (GLTwoBorelsProof.exists_cutoff n).choose
    hβ := (GLTwoBorelsProof.exists_cutoff n).choose_spec }

end

/-- A compact subgroup in good position for the minimal standard parabolic
works for every presentation. -/
theorem inducingSources : InducingSourcesStatement := by
  intro F _ _ G _ _ _
  constructor
  · intro hG d hs
    let p : G ⟶ G := 𝟙 G
    have : IsClosedImmersion p.hom.hom.left := IsClosedSubgroup.of_iso (Iso.refl G)
    obtain ⟨fam, K, hK, _, hmin, _⟩ := goodPositionIwasawaCompact F G G p hG
      hG.isParabolicSubgroup_id
    obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
    let D : InductionData F G := ⟨hG, K, hK, N, ρ, hρ, d, hs,
      Langlands.Automorphic.GroupSchemeFunctions.adelicDifferentialCommutator_of_smooth F G hs⟩
    refine ⟨D, rfl, ?_⟩
    intro P M _ _ _ p l hp hl
    obtain ⟨A, a, ha⟩ := exists_isSplitComponent M
    obtain ⟨r⟩ := parabolicRootPresentationExistence F G hG P M A p l a hp hl ha
    exact fam.isIwasawaCompact_of_presentation hmin r
  · intro D hK P M _ _ _ p l hp hl
    obtain ⟨A, a, ha⟩ := exists_isSplitComponent M
    obtain ⟨r⟩ := parabolicRootPresentationExistence F G D.hG P M A p l a hp hl ha
    obtain ⟨U, iU, π, hU, _, hπ, _⟩ := hl.exists_unipotentRadical_retraction
    have : IsClosedImmersion p.hom.hom.left := hp.isClosedSubgroup
    have hUp : IsClosedSubgroup (iU ≫ p) := hU.1.isClosedSubgroup.comp hp.isClosedSubgroup
    have : IsClosedImmersion (iU ≫ p).hom.hom.left := hUp
    have : IsAffineHom U.X.hom := hUp.isAffineHom
    have : IsAffine U.X.left := isAffine_of_isAffineHom U.X.hom
    have := (r.rationalCharacters_free_finite D.hG).2
    let : FiniteDimensional ℝ (RealCharacterParameter F P) := Module.Finite.base_change ℤ ℝ _
    let : Module.Free ℝ (RealCharacterParameter F P) :=
      Module.Free.of_divisionRing ℝ (RealCharacterParameter F P)
    exact ⟨inducingSource D p iU l π hπ hU a r (hK p l hp hl)
      (Module.finBasis ℝ (RealCharacterParameter F P)).equivFun.symm, rfl⟩

end Langlands.Stabilization.Spectral
