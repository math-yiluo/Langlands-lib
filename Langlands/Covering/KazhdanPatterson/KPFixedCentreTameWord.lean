import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameSupport
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTwistedConvolution
import Langlands.Covering.KazhdanPatterson.KPTameWordTrace

/-! # Products of standard tests in a tame central moment -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Correspondence
open Langlands.Unramified Langlands.Hecke.HeckeAlgebra

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Evaluate a word using multiplication in order, with `true` marking adjoints. -/
def kpCornerWord {B : Type} [Monoid B] [Star B] {ι : Type} (f : ι → B) (l : List (ι × Bool)) : B :=
  (l.map fun t => if t.2 then star (f t.1) else f t.1).prod

section Word
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsInvInvariant] (j : G →* D.cocycle.Extension)
  (hc : ∀ x, Continuous fun g => kpL2RightAction ν hν (j g) x)
  (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {m : ℕ}
  (f : Fin (m + 2) → Corner μ U hU) (X : Submodule ℂ (Lp ℂ 2 ν))
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- On a genuine isotypic summand with a fixed line in the local model,
all words have character equal to the product of the parameter scalars.
The bound on each letter is independent of the summand. -/
theorem kpIsotypicCharacter_word {ε : A →* ℂˣ} (hX : X ≤ kpGenuineL2 ν hν ε)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V)
    (ha : IsAdmissible τ) (hir : τ.IsIrreducible) (hi : IsKPL2RightTranslationIsotypic ν hν τ j X)
    (hd : Module.finrank ℂ (fixedVectors τ U.toSubgroup) = 1)
    (h0 : f 0 = 1) (hl : IsUnit (f (Fin.last (m + 1)))) :
    let s := standardHeckeScalar E (kpLocalSphericalParameter hν μ j hc U hU E f X)
    (∀ i, ‖s i‖ ≤ ∫ g, ‖f i g‖ ∂μ) ∧
    ∀ l : List (Fin (m + 2) × Bool), kpIsotypicCharacter μ hν j X
      (Character.cornerTestFunction μ U hU (kpCornerWord f l)) = kpCornerWord s l := by
  have hu := (genuine_of_kpIsotypic hX hir hi).1
  have hx : ∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ U, kpL2RightAction ν hν (j g) x = x := by
    obtain ⟨v,hv,-⟩ := finrank_eq_one_iff'.mp hd
    obtain ⟨T, ⟨hT,hτ⟩,hn⟩ := hi.1
    let F : τ.IntertwiningMap (MonoidHom.comp (kpL2RightAction ν hν) j) :=
      ⟨T, fun a => LinearMap.ext (hτ a)⟩
    have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
      (fun he => hn (congrArg Representation.IntertwiningMap.toLinearMap he))
    refine ⟨T v.val,hT _,fun he => hv (Subtype.ext (hinj (he.trans (map_zero T).symm))),?_⟩
    intro g hg
    rw [← hτ]
    exact congrArg T (v.property ⟨g,hg⟩)
  let χ := kpSphericalCornerCharacter μ τ ha U hU hd
  let s := standardHeckeScalar E (kpLocalSphericalParameter hν μ j hc U hU E f X)
  have hs (i) : s i = χ (f i) := by
    unfold s
    rw [kpLocalSphericalParameter_eq hν μ j hc U hU E f X τ ha hd h0 hl hi hx]
    exact kpSphericalTestParameter_spec μ τ ha U hU hd E f _ _ i
  have hcχ := kpSphericalCornerCharacter_bound_star μ τ ha U hU hd hu
  refine ⟨fun i => ?_, fun l => ?_⟩
  · exact (congrArg (fun z : ℂ => ‖z‖) (hs i)).le.trans (hcχ (f i)).1
  · rw [kpIsotypicCharacter_eq μ ha hi hir]
    change χ (kpCornerWord f l) = kpCornerWord s l
    unfold kpCornerWord
    rw [map_list_prod, List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    rintro ⟨i,b⟩ _
    cases b
    · exact (hs i).symm
    · exact (hcχ (f i)).2.trans (congrArg (starRingEnd ℂ) (hs i).symm)

end Word

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "L" => (C.datum.localCocycle (.inl v)).Extension
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "U" => kpLiftOpenSubgroup σ D
local notation "hU" => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
local notation "E" => CompletionPadic.padicField v

/-- Convolution by the word in the corner of the normalized tame splitting. -/
def tameWordFactor :
    letI := C.topology
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (_ϖ : Fvˣ),
      List (Fin (r+2) × Bool) → (L → ℂ) → L → ℂ := by
  let := C.topology
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := (D).locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  have := (D).t2Space
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ ϖ l b
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  exact kpTwistedConvolution μ U hU (C.traceLocalHomeomorph v D)
    (kpCornerWord (kpCoverStandardTest σ μ U hU ϖ) l) b

/-- All genuine discrete summands admit the same replacement of the test.
On the lifted support the multipliers are products of the standard Hecke
scalars of the ambient parameter and their complex conjugates. -/
theorem tameWord_replacement :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ) (b : L → ℂ),
      (∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) →
    ∀ {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ z : List (Fin (r+2) × Bool) → ℂ,
      (∀ l, IsKPSphericalReplacement hν X (.inl v) b (C.tameWordFactor v hv μ ϖ l b) (z l)) ∧
      (HasKPLiftedSupport hν X (.inl v) → ∀ l,
        z l = kpCornerWord (standardHeckeScalar E (C.tameParameter v hv hν μ ϖ X)) l) := by
  let := C.topology
  have := C.group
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
  intro ν hν hfin μ hμ ϖ b hb X hx
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let f := kpCoverStandardTest σ μ U hU ϖ
  refine ⟨fun l => kpIsotypicCharacter μ hν j X
    (Character.cornerTestFunction μ U hU (kpCornerWord f l)), ?_, ?_⟩
  · obtain ⟨V,_,_,τ,ha,hi,his,hd⟩ := C.exists_tameTraceModel v hv ν hν hfin X hx
    intro l
    exact isKPSphericalReplacement_twisted μ U hU (C.traceLocalHomeomorph v D) j
      (C.traceLocalEquiv_embedding v) ha hi his hd (kpCornerWord f l) b
      (fun k hk => hb _ ((C.traceLocalEquiv_level v hv k).mpr hk))
  · intro hs
    obtain ⟨V,_,_,τ,ha,hi,his,hd⟩ := C.hasTameLine_of_liftedSupport v hv hν hx hs
    exact (kpIsotypicCharacter_word hν μ j (C.continuous_twisted_orbit v D ν hν hfin)
      U hU E f X hx.1 τ ha hi his hd (kpCoverStandardTest_zero σ μ U hU ϖ)
      (kpCoverStandardTest_last_isUnit σ μ U hU ϖ)).2

end Local
end KPTraceCoverData
end Langlands.KazhdanPatterson
