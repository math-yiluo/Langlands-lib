import Langlands.Covering.KazhdanPatterson.KPFixedCentreOccurrence
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSourceRow

/-! # A single comparison giving the lift at every finite place -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open NormalizedTwoCocycle.Extension (projection)
open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical
namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c)

set_option maxHeartbeats 3200000

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r') (a b : HeightOneSpectrum (𝓞 K))
  (T : Finset (HeightOneSpectrum (𝓞 K)))
set_option hygiene false in
local notation "L" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
set_option hygiene false in
local notation "E" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

/-- A lift everywhere that is unique even among subspaces lifting off `T`.
The auxiliary places will both be outside `T`. -/
def HasLiftUniqueOff (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)},
      IsKPQuotientRightInvariant C.datum C.rationalLift ν → Prop := by
  let := C.topology
  intro ν hν
  exact ∃ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
    HasKPCentralAction ν hν Ω X ∧ (∀ v, L v ν hν S X) ∧
    ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
      HasKPCentralAction ν hν Ω Y → (∀ v ∉ T, L v ν hν S Y) → Y = X

/-- The row of the two source types suffices for existence at all finite
places and uniqueness among lifts off the free set. -/
theorem liftUniqueOff_of_sourceRow (ha : a ∉ T) (hb : b ∉ T)
    (D : ∀ w : HeightOneSpectrum (𝓞 K),
      LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ)))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    {Va Vb Wa Wb : Type} [AddCommGroup Va] [Module ℂ Va] [AddCommGroup Vb] [Module ℂ Vb]
    [AddCommGroup Wa] [Module ℂ Wa] [AddCommGroup Wb] [Module ℂ Wb]
    (ρa : Representation ℂ (kpFinitePlaceTwistedCocycle hζ a c C.hc C.ρ).Extension Va)
    (ρb : Representation ℂ (kpFinitePlaceTwistedCocycle hζ b c C.hc C.ρ).Extension Vb)
    (πa : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K a).Completion) Wa)
    (πb : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K b).Completion) Wb)
    (hta : C.IsFixedCentreTarget a e S (D a) Ω ρa πa)
    (htb : C.IsFixedCentreTarget b e S (D b) Ω ρb πb)
    (hsa : JacquetLanglands.IsEssentiallySquareIntegrable πa)
    (hsb : JacquetLanglands.IsEssentiallySquareIntegrable πb) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : F → HeightOneSpectrum (𝓞 K) → Type}
      [∀ i w, AddCommGroup (U i w)] [∀ i w, Module ℂ (U i w)]
      (π : ∀ i w, Representation ℂ (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension (U i w)),
      IsKPDiscreteFamily hν C.ε.val (fun X => HasKPCentralAction ν hν Ω X ∧
        E a ν hν X ∧ E b ν hν X ∧ ∀ w ∉ T, w ≠ a → w ≠ b → L w ν hν S X) F →
      ∀ hπ : ∀ (i : F) w, C.HasFixedCentreComponent w (D w) Ω (w = a ∨ w = b ∨ w ∉ T)
        (FixedCentreOrdinaryCondition w e S a b) hν i.val (π i w),
    let G := fun v : T => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v.1).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v.1).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v.1).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v.1).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
      exact (D v.1).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      {W : T → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
      (τ : ∀ v, Representation ℂ (G v) (W v)) (ht : ∀ v, IsAdmissible (τ v)),
      ∀ {Y : T → Type} [∀ v, AddCommGroup (Y v)] [∀ v, Module ℂ (Y v)]
      (σ : ∀ v : T, Representation ℂ
        (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v.1).Completion) (Y v)),
      (∀ v : T, C.IsFixedCentreTarget v.1 e S (D v.1) Ω (τ v) (σ v)) →
      HasKPSourceRow (fun i : F => Nonempty ((π i a).Equiv ρa) ∧ Nonempty ((π i b).Equiv ρb)) μ
        (fun i v => π i v.1) (fun i v => (hπ i v.1).1) τ ht →
      C.HasLiftUniqueOff e S T Ω hν := by
  let := C.topology
  intro ν hν F U g m π hF hπ G
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v.1).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v.1).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v.1).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v.1).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
    exact (D v.1).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro μ haar W gw mw τ ht Y gy my σ hτ hrow
  have hz (i : F) := (hF.1 i.val i.property).2.1
  have ea (i : F) := C.globalLift_iff_target_equiv a e S (D a) Ω ρa πa hta (π i a)
    (hz i) (hπ i a).1 (hπ i a).2.1 (hπ i a).2.2.1
  have eb (i : F) := C.globalLift_iff_target_equiv b e S (D b) Ω ρb πb htb (π i b)
    (hz i) (hπ i b).1 (hπ i b).2.1 (hπ i b).2.2.1
  obtain ⟨i, ⟨hia, hib⟩, hi, he⟩ := hrow.single (fun v => (hτ v).2.2.1)
    (fun j v => (hπ j v.1).2.1)
  refine ⟨i.val, (hF.1 i.val i.property).1, hz i, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ T
    · let w : T := ⟨v, hv⟩
      exact (C.globalLift_iff_target_equiv v e S (D v) Ω (τ w) (σ w) (hτ w) (π i v)
        (hz i) (hπ i v).1 (hπ i v).2.1 (hπ i v).2.2.1).mpr (he w)
    by_cases hva : v = a
    · subst v
      exact (ea i).mpr hia
    by_cases hvb : v = b
    · subst v
      exact (eb i).mpr hib
    exact (hF.1 i.val i.property).2.2.2.2 v hv hva hvb
  · intro Z hZ hΩ hout
    have hza := (C.globalLift_iff_target_isotypic a e S (D a) Ω ρa πa hta hΩ).mp (hout a ha)
    have hzb := (C.globalLift_iff_target_isotypic b e S (D b) Ω ρb πb htb hΩ).mp (hout b hb)
    have hEa : E a ν hν Z := ⟨Va, Wa, _, _, _, _, ρa, πa, hza,
      ⟨D a, C.isHomeomorph_twisted a (D a), hta.2.2⟩, hsa⟩
    have hEb : E b ν hν Z := ⟨Vb, Wb, _, _, _, _, ρb, πb, hzb,
      ⟨D b, C.isHomeomorph_twisted b (D b), htb.2.2⟩, hsb⟩
    refine hF.eq_of_single (R := fun X => L a ν hν S X ∧ L b ν hν S X) ?_ i
      (fun j hj => hi j ⟨(ea j).mp hj.1, (eb j).mp hj.2⟩) Z hZ
      ⟨hΩ, hEa, hEb, fun v hv _ _ => hout v hv⟩ ⟨hout a ha, hout b hb⟩
    intro X Z' hZ' hu hl
    have transport (v) (hv : L v ν hν S Z') : L v ν hν S X := by
      obtain ⟨V, W', _, _, _, _, ρ, π', his, hc, h⟩ := hv
      exact ⟨V, W', _, _, _, _, ρ, π', hu.isotypic hZ'.2.1 his, hc, h⟩
    exact ⟨transport a hl.1, transport b hl.2⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
