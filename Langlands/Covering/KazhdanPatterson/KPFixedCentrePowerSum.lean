import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerWeight
import Langlands.Covering.KazhdanPatterson.KPFixedCentreComponents

/-! # Products of local traces in central sector sums -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
local notation "P" => Global.FinitePlace K
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((T) v)
local notation "εᵥ" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "ι" => fun v => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open Langlands.TraceFormula Langlands.Analysis

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  {hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ}
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}

/-- Local data of one summand of the full central sector, without any
local matching or ellipticity restriction. -/
def IsSectorModel (v : P) (S : LocalSplitData (projection ((T) v))) (Ω : Z →* ℂˣ)
    (hδ : IsKPQuotientRightInvariant D C.rationalLift δ) (J : Submodule ℂ (Lp ℂ 2 δ))
    {E : Type} [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ ((W) v) E) : Prop :=
  letI := S.topology
  IsAdmissible ρ ∧ ρ.IsIrreducible ∧ IsKPL2RightTranslationIsotypic δ hδ ρ ((ι) v) J ∧
    IsUnitarizable ρ ∧ Langlands.Classification.HasScalarCharacter ρ (Subgroup.center _).subtype
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) ∧
    (∀ t x, ρ (inl ((T) v) t) x = (((εᵥ) v).val t : ℂ) • x)

/-- Choose models once, over the entire sector and all finite places. -/
theorem exists_sectorModels [IsFiniteMeasure δ] (hX : IsKPSectorExpansion hδ C.ε.val Ω X)
    (S : ∀ v : P, LocalSplitData (projection ((T) v))) :
    ∃ (U : X → P → Type) (_ : ∀ j v, AddCommGroup (U j v)) (_ : ∀ j v, Module ℂ (U j v))
      (π : ∀ j v, Representation ℂ ((W) v) (U j v)),
      ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v) := by
  have h (j : X) (v : P) : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℂ E)
      (ρ : Representation ℂ ((W) v) E), C.IsSectorModel v (S v) Ω hδ j.val ρ := by
    obtain ⟨hj,hz⟩ := hX.1 j.val j.property
    obtain ⟨E,g,m,ρ,ha,hi,his,hu,hc,hg,_⟩ := C.exists_fixedCentreComponent v (S v) Ω False
      (fun _ _ _ _ => True) inferInstance hj hz False.elim
    exact ⟨E,g,m,ρ,ha,hi,his,hu,hc,hg⟩
  choose U g m π hπ using h
  exact ⟨U,g,m,π,hπ⟩

private theorem remove_multipliers {I : Type} {w r : I → ℂ} {b : ℂ}
    (hw : ∀ i, w i = b * r i) (hb : b ≠ 0) (A : I → Prop) (z : ℂ)
    (hs : HasSum (fun i => if A i then w i else 0) z) :
    HasSum (fun i => if A i then r i else 0) (z / b) := by
  rw [div_eq_mul_inv, mul_comm]
  apply (hs.mul_left b⁻¹).congr_fun
  intro i
  by_cases hi : A i <;> simp [hi,hw,hb]

variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]

/-- One coefficient function gives the summands and every selected sum for
all pairs realizing the local power trace identities. -/
def HasPowerSum (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (dg : Measure M) (τ : Measure (Subgroup.center M))
    (Ω : Z →* ℂˣ) (p : ∀ w, Measure (Subgroup.center (B w))) (F : ∀ w, B w → ℂ)
    (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((T) v)))
    {U : X → P → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]
    (π : ∀ j v, Representation ℂ ((W) v) (U j v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (_ : ∀ j v, IsAdmissible (π j v))
      (_ : X → ℂ), Prop := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ d
  let u := kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
  exact ∀ (l : ∀ w, (L) w → ℂ) (y : ∀ w, B w → ℂ) (a b : P → ℂ)
      (f : ∀ v : Y, SchwartzBruhat ((W) v.val)) (s : KPTraceCentralTest Γ) (w : X → ℂ),
    (∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (l (.inl v.val)) (y (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (f v)) →
    (∀ v ∉ Y, u y (.inl v) = F (.inl v)) → (∀ v, u y (.inr v) = F (.inr v)) →
    (∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → s.ω y = Ω x) → s.μ = τ →
    IsKPRestrictedTest (D).liftedLevel (kpTraceCoverRestriction D Ω) (u y) →
    HasKPSectorWeights hδ X s dg (u y) w →
    let r := fun j => (∏ v : Y, Character.distribution (ν v.val) (π j v.val) (hπ j v.val) (f v)) * d j
    let m := ∏ v : Y, b v.val
    (∀ j, w j = m * r j) ∧ (m ≠ 0 → ∀ (A : X → Prop) (z : ℂ),
      HasSum (fun j => if A j then w j else 0) z → HasSum (fun j => if A j then r j else 0) (z / m))

variable [∀ w, BorelSpace (C.datum.localCocycle w).Extension]
  [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [IsFiniteMeasure δ]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}

/-- Sector coefficients for a fixed complement and central measure. No
nonzero reference weight or nonempty family of tests is required. -/
theorem exists_powerSum (hn : δ ≠ 0) (hΩ : Compat χ Ω) (τ : Measure (Subgroup.center M))
    [τ.IsHaarMeasure] (p : ∀ w : V, Measure (Subgroup.center (B w))) [∀ w, (p w).IsHaarMeasure]
    (F : ∀ w, B w → ℂ) (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((T) v)))
    (π : ∀ j v, Representation ℂ ((W) v) (U j v))
    (h : ∀ j v, C.IsSectorModel v (S v) Ω hδ j.val (π j v)) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure] (hπ : ∀ j v, IsAdmissible (π j v)),
      ∃ d, C.HasPowerSum hδ X dg τ Ω p F Y S π μ ν hπ d := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro μ ν hμ hν hπ
  by_cases hex : ∃ (R : ∀ w, B w → ℂ) (t : KPTraceCentralTest Γ) (w : X → ℂ),
      (∀ v ∉ Y, R (.inl v) = F (.inl v)) ∧ (∀ v, R (.inr v) = F (.inr v)) ∧
      (∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t.ω y = Ω x) ∧ t.μ = τ ∧
      IsKPRestrictedTest (D).liftedLevel (kpTraceCoverRestriction D Ω) R ∧ HasKPSectorWeights hδ X t dg R w
  · obtain ⟨R,t,w,hout,hinf,ht,hτ,hR,hw⟩ := hex
    have : t.μ.IsHaarMeasure := hτ.symm ▸ inferInstanceAs τ.IsHaarMeasure
    choose d hd using fun j : X => C.exists_powerWeight hw hn hΩ ht hR p j Y S (π j)
      (fun v => (h j v).2.1) (fun v => (h j v).2.2.1) (fun v => (h j v).2.2.2.2.2)
      μ ν (hπ j)
    refine ⟨d,?_⟩
    intro l y a b f s w' htr ho hi hs hτ' _ hw'
    have he (j : X) : w' j = (∏ v : Y, b v.val) *
        ((∏ v : Y, Character.distribution (ν v.val) (π j v.val) (hπ j v.val) (f v)) * d j) := by
      rw [hd j l y a b f s w' htr (fun v hv => (ho v hv).trans (hout v hv).symm)
        (fun v => (hi v).trans (hinf v).symm) hs (hτ'.trans hτ.symm) hw', Finset.prod_mul_distrib, mul_assoc]
    exact ⟨he, remove_multipliers he⟩
  · refine ⟨0,?_⟩
    intro l y a b f s w htr ho hi hs hτ hR hw
    exact (hex ⟨_,s,w,ho,hi,hs,hτ,hR,hw⟩).elim

end KPTraceCoverData
end Langlands.KazhdanPatterson
