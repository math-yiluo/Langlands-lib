import Langlands.Covering.KazhdanPatterson.KPStandardCosetDetermination
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace
import Langlands.Covering.KazhdanPatterson.KPIsotypicCharacter
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

/-! # Tame spherical character determination at fixed centre -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa _root_.MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open Hecke.HeckeAlgebra.Corner

attribute [local instance] trivialCoefficientAction

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation F) ϖ)

local notation "Z" => Subgroup.center σ.Extension
local notation "ι" => Subgroup.subtype (Subgroup.center σ.Extension)
variable (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (r + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ σ.Extension V) (τ : Representation ℂ σ.Extension W)

include hϖ hζ hH hσ hn1 hA in
/-- At fixed central character the standard parameters detect equivalence
for all ranks and twists. -/
theorem equiv_of_kpCoverStandardParameter_fixedCentre (hgen : HasKPStandardGenerators F r ϖ)
    (χ : Z →* ℂˣ) (hχ : ∀ z v, ρ (ι z) v = (χ z : ℂ) • v)
    (hψ : ∀ z v, τ (ι z) v = (χ z : ℂ) • v) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
      (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ha : IsAdmissible ρ) (hb : IsAdmissible τ),
    ρ.IsIrreducible → τ.IsIrreducible →
    (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
    let K := kpLiftOpenSubgroup σ D
    let hK := isCompact_kpLiftOpenSubgroup hD
    ∀ (da : Module.finrank ℂ (fixedVectors ρ D.lift.range) = 1)
      (db : Module.finrank ℂ (fixedVectors τ D.lift.range) = 1)
      {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p),
    kpCoverStandardParameter σ μ K hK ϖ ρ ha da E =
      kpCoverStandardParameter σ μ K hK ϖ τ hb db E → Nonempty (ρ.Equiv τ) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ ha hb hi hj hρ K hK da db p hp E heq
  let α := kpSphericalCornerCharacter μ ρ ha K hK da
  let β := kpSphericalCornerCharacter μ τ hb K hK db
  have he (i) : α (kpCoverStandardTest σ μ K hK ϖ i) = β (kpCoverStandardTest σ μ K hK ϖ i) := by
    unfold α β
    rw [← kpCoverStandardParameter_spec σ μ K hK ϖ ρ ha da E, heq,
      kpCoverStandardParameter_spec σ μ K hK ϖ τ hb db E]
  have : Nontrivial (fixedVectors ρ D.lift.range) := Module.nontrivial_of_finrank_eq_succ da
  obtain ⟨x, hx⟩ := exists_ne (0 : fixedVectors ρ D.lift.range)
  have hx' : (x : V) ≠ 0 := fun h => hx (Subtype.ext h)
  have hε (a) : χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a :=
    Units.ext (smul_left_injective ℂ hx' ((hχ _ x).symm.trans (hρ a x)))
  have hu (z : Z) (hz : z.val ∈ D.lift.range) : χ z = 1 :=
    Units.ext (smul_left_injective ℂ hx' ((hχ z x).symm.trans
      ((show ρ z.val x = x from x.property ⟨_, hz⟩).trans (one_smul ℂ (x : V)).symm)))
  have hz : ∀ z g, Commute (ι z) g := fun z g => (Subgroup.mem_center_iff.mp z.property g).symm
  have ht := kpSphericalPositiveTransfer hD hζ hn1 hA H c hH hσ ε χ
    (kpScalarPowerCharacter σ hA hσ χ) hε hu (fun _ => rfl)
  exact equiv_of_sphericalCorner_eq μ K hK hz ρ ha da τ hb db
    (fun a : Fin (r + 1) → Fˣ => sectionMap σ (diagonalUnits (a ^ n)))
    (fun a => kpDiagonalHalfModulus F (a ^ n)) ht.2.2.1 hi hj hχ hψ
    (kpPowerCosetValue_eq_of_standard hϖ μ K hK ρ τ ha da hb db hgen rfl ht hχ hψ he)

end Local

namespace KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v

/-- A nonzero vector in the subspace fixed under the local integral splitting. -/
abbrev tameFixed :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant _ _ ν), Submodule ℂ (Lp ℂ 2 ν) → Prop := by
  let := C.topology
  intro ν hν X
  exact ∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ (D).lift.range, kpL2RightAction ν hν (j g) x = x

set_option maxHeartbeats 4800000 in
/-- Two genuine summands at a common centre with the same tame parameter
and nonzero integral fixed vectors have identical local distribution characters. -/
theorem isotypicCharacter_eq_of_tameParameter {ϖ : Fvˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hgen : HasKPStandardGenerators Fv r ϖ) :
    letI := C.topology
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    letI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure (σ).Extension) [μ.IsHaarMeasure]
      {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν) [IsFiniteMeasure ν]
      (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
      {X Y : Submodule ℂ (Lp ℂ 2 ν)},
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
    HasKPCentralAction ν hν Ω X → HasKPCentralAction ν hν Ω Y →
    C.tameFixed v hv hν X →
    C.tameFixed v hv hν Y →
    C.tameParameter v hv hν μ ϖ X = C.tameParameter v hv hν μ ϖ Y →
    kpIsotypicCharacter μ hν j X = kpIsotypicCharacter μ hν j Y := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ hμ ν hν hfin Ω X Y hX hY hΩ hΩ' hx hy he
  have := localSplit_secondCountableTopology σ D
  obtain ⟨V, _, _, ρ, ha, hi, his, hline⟩ := C.exists_tameTraceModel v hv ν hν hfin X hX
  obtain ⟨W, _, _, τ, hb, hj, hjs, hline'⟩ := C.exists_tameTraceModel v hv ν hν hfin Y hY
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  have hc := C.continuous_twisted_orbit v D ν hν hfin
  have da := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU X ρ his hx ha.1)
  have db := hline' (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j hc U hU Y τ hjs hy hb.1)
  let E := CompletionPadic.padicField v
  let f := kpCoverStandardTest σ μ U hU ϖ
  have h0 := kpCoverStandardTest_zero σ μ U hU ϖ
  have hl := kpCoverStandardTest_last_isUnit σ μ U hU ϖ
  have heq : kpCoverStandardParameter σ μ U hU ϖ ρ ha da E =
      kpCoverStandardParameter σ μ U hU ϖ τ hb db E :=
    (kpLocalSphericalParameter_eq hν μ j hc U hU E f X ρ ha da h0 hl his hx).symm.trans
      (he.trans (kpLocalSphericalParameter_eq hν μ j hc U hU E f Y τ hb db h0 hl hjs hy))
  have hd (a b : Fin (r + 1) → Fvˣ) :
      σ (diagonalUnits a, diagonalUnits b) = torusPairing Hv c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  obtain ⟨e⟩ := equiv_of_kpCoverStandardParameter_fixedCentre hϖ (C.tameSplit_normalized v hv)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_residueNormalizedAbsoluteValue_natCast v hv) (kpFinitePlace_rootsOfUnity_pow v)
    Hv c (Or.inr rfl) hd (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    ρ τ hgen (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω)
    (hΩ.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hi)
    (hΩ'.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v hjs hj) μ ha hb hi hj
    (kpTraceIsotypic C v hX ρ his hi).2 da db E heq
  rw [kpIsotypicCharacter_eq μ ha his hi, kpIsotypicCharacter_eq μ hb hjs hj]
  exact Character.distribution_eq_of_equivariant μ ρ ha τ hb e.toLinearEquiv
    (fun g x => LinearMap.congr_fun (e.isIntertwining' g) x)

end Local
end KPTraceCoverData
end Langlands.KazhdanPatterson
