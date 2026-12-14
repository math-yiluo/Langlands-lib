import Langlands.Covering.KazhdanPatterson.KPRankTwoSphericalEmbedding
import Langlands.Covering.KazhdanPatterson.KPRankTwoSelbergComparison
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypic
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear.Iwasawa (diagonalUnits)
open WeilHilbertSymbol

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

private theorem transport_normalized_level {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
    {σ τ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
    (heq : ∀ g h, σ (g, h) = τ (g, h)) (e : σ.Extension ≃* τ.Extension)
    (hl : ∀ x, (e x).left = x.left) (hr : ∀ x, (e x).right = x.right)
    {D : LocalSplitData (projection τ)} (hD : IsKPNormalizedIntegralSplitData τ D hn) :
    ∀ {A : Type} [Group A] (φ : A ≃* τ.Extension) (U : Subgroup A),
      D.lift.range = U.map φ.toMonoidHom →
    ∃ B : LocalSplitData (projection σ), IsKPNormalizedIntegralSplitData σ B hn ∧
      B.lift.range = U.map (φ.trans e.symm).toMonoidHom := by
  have hστ : σ = τ := by
    have ht : σ.toFun = τ.toFun := funext fun x => heq x.1 x.2
    cases σ; cases τ; congr
  subst τ
  have he : e = MulEquiv.refl _ := MulEquiv.ext fun x =>
    NormalizedTwoCocycle.Extension.ext (hl x) (hr x)
  subst e
  intro A _ φ U hU
  exact ⟨D, hD, hU⟩

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
    (v : HeightOneSpectrum (𝓞 K))

local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Gv" => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "ev" => (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs).trans
  (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ).symm
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "jv" => kpFinitePlaceTwistedAdelicEmbedding hζ v 0 C.hc C.ρ C.hJ C.s C.hs

local notation "Av" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 C.hc C.ρ C.hJ C.s C.hs

private theorem twisted_left (x : (Gv).Extension) :
    (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ x).left = x.left := mul_one x.left

private theorem mapData_right {A B : Type} [Group A] [CommGroup B]
    {σ τ : CentralTwoCocycle A B}
    (m : NormalizedTwoCocycle.MapData σ τ (MulEquiv.refl B).toMonoidHom
      (MulEquiv.refl A).toMonoidHom) (x : σ.Extension) :
    (NormalizedTwoCocycle.MapData.equivOfEquivs (MulEquiv.refl B)
      (MulEquiv.refl A) m x).right = x.right := rfl

private theorem twisted_right (x : (Gv).Extension) :
    (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ x).right = x.right := by
  unfold kpFinitePlaceTwistedCoverEquiv
  exact mapData_right _ x

set_option maxHeartbeats 500000 in
/-- The tame adelic level is the normalized integral lift also in twisted coordinates. -/
theorem exists_normalized_twisted_level (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    ∃ D : LocalSplitData (projection Gv),
      IsKPNormalizedIntegralSplitData Gv D (kpFinitePlace_natCast_ne_zero v) ∧
      D.lift.range = ((Av).liftedLevel (.inl v)).map (ev).toMonoidHom := by
  exact transport_normalized_level (kpFinitePlaceTwistedCocycle_apply hζ v 0 C.hc C.ρ)
    (kpFinitePlaceTwistedCoverEquiv hζ v 0 C.hc C.ρ) (twisted_left C v) (twisted_right C v)
    (isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData hζ v 0 C.hc C.ρ C.hJ C.s C.hs hv)
    (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v 0 C.hc C.ρ C.hJ C.s C.hs)
    ((Av).liftedLevel (.inl v))
    (kpFinitePlaceIntegralSplitData_lift_range hζ v 0 C.hc C.ρ C.hJ C.s C.hs hv)

/-- The rank-two diagonal pairing in the twisted coordinates at twist zero. -/
theorem twisted_diagonal_zero (t u : Fin 2 → Fvˣ) :
    Gv (diagonalUnits t, diagonalUnits u) = torusPairing Hv 0 t u :=
  (kpFinitePlaceTwistedCocycle_apply hζ v 0 C.hc C.ρ _ _).trans
    (kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v t u)

variable [CompactSpace (AdeleQuotient K)]

set_option maxHeartbeats 1800000 in
/-- A spherical local model of a discrete summand gives the outside power parameters. -/
theorem outsidePrincipalEmbedding_of_spherical :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {Y : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    ∀ (D : LocalSplitData (projection Gv)),
      IsKPNormalizedIntegralSplitData Gv D (kpFinitePlace_natCast_ne_zero v) →
    letI := D.topology
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (Gv).Extension W),
      IsSmooth π → IsKPL2RightTranslationIsotypic ν hν π jv Y → π.IsIrreducible →
      fixedVectors π D.lift.range ≠ ⊥ →
      ∃ z, KPOutsidePrincipalEmbedding hζ v C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ν hν Y z := by
  let := C.topology
  intro ν hν Y hY D hD
  let := D.topology
  intro W _ _ π hs his hi hk
  have hg := (kpTraceIsotypic C v hY π his hi).2
  let L : KPGenuineSmoothRep.{0,0} Gv D.topology εv := ⟨SmoothRep.of π hs, hg⟩
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨P, he, hp⟩ := exists_rankTwo_spherical_embedding Hv (C.twisted_diagonal_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) hD L hi ⟨x, hne, hx⟩
  exact ⟨_, D, C.twisted_diagonal_zero v, P, C.isHomeomorph_twisted v D, hp, L, hi, his, he⟩

set_option maxHeartbeats 1000000 in
/-- Existence of an inducing pair outside a finite set depending on the summand. -/
def HasCofiniteOutsideParameters : Prop :=
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν} [IsFiniteMeasure ν]
      {Y : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ z, KPOutsidePrincipalEmbedding hζ v C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ν hν Y z

set_option maxHeartbeats 2600000 in
/-- Each discrete summand admits outside parameters at cofinitely many finite places. -/
theorem eventually_outsidePrincipalEmbedding : C.HasCofiniteOutsideParameters := by
  let := C.topology
  let := C.group
  intro ν hν hfin Y hY
  filter_upwards [kpDiscreteSphericalComponent K n hζ 1 0 C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff
    C.hTor C.levels C.proj ν hν hfin Y hY.2.2.1] with w hw
  obtain ⟨D, hD, hlev⟩ := C.exists_normalized_twisted_level w hw.1
  have hd := C.isHomeomorph_twisted w D
  let := D.topology
  obtain ⟨U, _, _, π, ha, his, hi⟩ := kpDiscreteFiniteComponent K n hζ 1 0 C.hc C.ρ C.J C.hJ
    C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin w D hd Y hY.2
  apply C.outsidePrincipalEmbedding_of_spherical w hY D hD π ha.1 his hi
  rw [hlev]
  exact (hw.2 D hd).2.2 U π ha.1 his

end KPTraceCoverData
end Langlands.KazhdanPatterson
