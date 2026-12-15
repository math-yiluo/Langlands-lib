import Langlands.Covering.KazhdanPatterson.KPFixedCentreOccurrence
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSupport
import Langlands.Covering.KazhdanPatterson.KPTraceSphericalCharacter
import Langlands.Covering.KazhdanPatterson.KPTameLiftParameter

/-! # Recognition of fixed-centre tame targets by their standard parameters -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "U" => kpLiftOpenSubgroup σ (C.tameSplit v hv)
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

variable (S : CuspidalOperatorRealization K r) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)

/-- A parameter realized by a spherical fixed-centre target for the local
component of the prescribed cuspidal representation. -/
def HasTameTarget :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (_μ : Measure G) [_μ.IsHaarMeasure], Fvˣ → Eigenvalues (r+1) → Prop := by
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro μ _ ϖ u
  exact ∃ (V W : Type) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ G V) (ρ : Representation ℂ (GeneralLinear (r+1) Fv) W)
    (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1),
    C.IsFixedCentreTarget v e S D Ω τ ρ ∧ C.tameModelParameter v hv μ ϖ τ ha hd = u

omit [CompactSpace (AdeleQuotient K)] in
/-- Passage from a spherical local model to a nonzero fixed vector in the
ambient subspace. -/
theorem tameFixed_of_line :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {X : Submodule ℂ (Lp ℂ 2 ν)}, C.HasTameLine v hv hν X → C.tameFixed v hv hν X := by
  let := C.topology
  let := (D).topology
  intro ν hν X hx
  obtain ⟨V,_,_,τ,_,hir,hi,hd⟩ := hx
  obtain ⟨y,hy,-⟩ := finrank_eq_one_iff'.mp hd
  obtain ⟨T, ⟨hT,hτ⟩,hn⟩ := hi.1
  let F : τ.IntertwiningMap (MonoidHom.comp (kpL2RightAction ν hν) j) :=
    ⟨T, fun a => LinearMap.ext (hτ a)⟩
  have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
    (fun he => hn (congrArg Representation.IntertwiningMap.toLinearMap he))
  refine ⟨T y.val,hT _,fun he => hy (Subtype.ext (hinj (he.trans (map_zero T).symm))),?_⟩
  intro g hg
  rw [← hτ]
  exact congrArg T (y.property ⟨g,hg⟩)

/-- In the specified central sector and on lifted support, the local lift
is equivalent to equality with the target parameter. -/
theorem globalLift_iff_tameTarget :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
    IsUniformizingElement (ValuativeRel.valuation Fv) ϖ → HasKPStandardGenerators Fv r ϖ →
    ∀ (X : Submodule ℂ (Lp ℂ 2 ν)), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    HasKPCentralAction ν hν Ω X → HasKPLiftedSupport hν X (.inl v) →
    ∀ u, C.HasTameTarget v hv e S Ω μ ϖ u →
    (IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S X ↔
      C.tameParameter v hv hν μ ϖ X = u) := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro ν hν hfin μ hμ ϖ hϖ hgen X hX hΩ hs u ht
  obtain ⟨V,W,_,_,_,_,τ,ρ,ha,hd,hτ,rfl⟩ := ht
  rw [C.globalLift_iff_target_isotypic v e S D Ω τ ρ hτ hΩ]
  have hx := C.tameFixed_of_line v hv (C.hasTameLine_of_liftedSupport v hv hν hX hs)
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  have eqn {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
      (hb : IsAdmissible π) (db : Module.finrank ℂ (fixedVectors π (D).lift.range) = 1)
      (his : IsKPL2RightTranslationIsotypic ν hν π j X) :
      C.tameParameter v hv hν μ ϖ X = C.tameModelParameter v hv μ ϖ π hb db :=
    kpLocalSphericalParameter_eq hν μ j hc U hU E (kpCoverStandardTest σ μ U hU ϖ) X π hb db
      (kpCoverStandardTest_zero σ μ U hU ϖ) (kpCoverStandardTest_last_isUnit σ μ U hU ϖ) his hx
  refine ⟨eqn τ ha hd, fun he => ?_⟩
  obtain ⟨B, _, _, π, hb, hj, his, db⟩ := C.hasTameLine_of_liftedSupport v hv hν hX hs
  have hπ := (kpTraceIsotypic C v hX π his hj).2
  have hdg (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨j'⟩ := equiv_of_kpCoverStandardParameter_fixedCentre hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) hdg εv π τ hgen (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω)
    (hΩ.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hj) hτ.2.1 μ hb ha hj hτ.2.2.1 hπ db hd E
    ((eqn π hb db his).symm.trans he)
  exact his.of_precomp_equiv j'.symm

end Local
end Langlands.KazhdanPatterson.KPTraceCoverData
