import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerTensor

/-! # Varying regular power tests away from one fixed orbital pair -/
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
open scoped NNReal
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i

open JacquetLanglands BaseChange
local notation "P" => Global.FinitePlace K
variable [∀ w : KTheory.NumberFieldPlace K,
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
  {m : ∀ w, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))}
  {p : ∀ w, Measure (Subgroup.center (C.datum.localCocycle w).Extension)}
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
local notation "fc" => kpTensorCentralAverages m ((χ') χ)
local notation "uc" => kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((T) v)

local notation "j" => fun v => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v

private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)) :=
  inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v))))

/-- Pointwise matching on `Y`, orbital matching elsewhere, and tame units
outside the union of `Y` and one fixed place `i`. -/
def HasOrbitalPowerTensor (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w : V, Measure (Subgroup.center (B w))) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (i : P) (Y : Finset P)
    (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  kpTraceTensorFactors D C.ε.val f u ∧
    (∀ v : P, IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v))) ∧
    C.HasOutsideUnits (insert i Y) (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) ∧
    C.HasEllipticMatchingFactors Y (kpTensorCentralAverages m ((χ') χ) f)
      (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) .orbital

/-- The two fixed tests are independent of the Schwartz–Bruhat functions
on `Y`. One elliptic power factor suffices for the support condition. -/
theorem HasOutsideUnits.exists_orbitalPowerTensor {Y : Finset P} (i : P) (hi : i ∉ Y)
    (h : C.HasOutsideUnits (insert i Y) ((fc) l₀) ((uc) u₀))
    (l₁ : SchwartzBruhat ((G) i)) (y₁ : B (.inl i) → ℂ)
    (h₁ : C.LocalTest (.inl i) l₁ y₁) (hy₁ : IsLocallyConstant y₁)
    (horb : kpTraceFiniteMatch C i (@centerAverage ((L) (.inl i)) _ _ (m (.inl i)) ((χ') χ (.inl i)) l₁)
      (centerAverage (p (.inl i)) (kpTraceCoverRestriction D Ω (.inl i)) y₁))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : Compat χ Ω)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    (S : ∀ v : P, LocalSplitData (projection ((T) v))) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure],
    ∃ a b : P → ℂ, (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
    ∀ (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ),
      (∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v))) →
      C.MatchesAtInfinity .orbital ((fc) fArch) ((uc) uArch) →
    ∀ t : ∀ v : Y, SchwartzBruhat ((W) v.val),
      (∀ v, Function.support (t v) ⊆ kpRegularPowerLocus ((T) v.val)) →
      (∃ v, Function.support (t v) ⊆ kpEllipticPowerLocus ((T) v.val)) →
    ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), C.HasOrbitalPowerTensor m p χ Ω i Y f u ∧
      f (.inl i) = (l₁ : (G) i → ℂ) ∧ u (.inl i) = y₁ ∧
      (∀ v, f (.inr v) = fArch (.inr v) ∧ u (.inr v) = uArch (.inr v)) ∧
      (∀ v ∉ insert i Y, f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v)) ∧
      ∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (f (.inl v.val)) (u (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (t v) := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  intro μ ν hμ hν
  let : ∀ v : P, Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
    fun _ => Fintype.ofFinite _
  have hsel (v : P) : ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      C.HasPowerTraceFactors v (m (.inl v)) (p (.inl v)) (S v) (μ v) (ν v) a b χ Ω := by
    let : MeasurableSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v))))
    have : BorelSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
    let m₀ : Measure (Subgroup.center ((G) v)) := m (.inl v)
    have : m₀.IsHaarMeasure := inferInstanceAs (m (.inl v)).IsHaarMeasure
    obtain ⟨a,b,ha,hb,hab⟩ := C.exists_powerTraceFactors v m₀ (p (.inl v)) (S v) (μ v) (ν v)
    exact ⟨a,b,ha,hb,hab χ Ω hΩ hχ⟩
  choose a b hab using hsel
  refine ⟨a,b,fun v => ⟨(hab v).1,(hab v).2.1⟩,?_⟩
  intro fArch uArch hinf hm t ht he
  choose l y hy using (fun v : Y => (hab v.val).2.2 (t v) (ht v))
  let fl : ∀ v : P, (G) v → ℂ := Function.update (fun v => (l₀) (.inl v)) i l₁
  let uy : ∀ v : P, B (.inl v) → ℂ := Function.update (fun v => u₀ (.inl v)) i y₁
  let f : ∀ w : V, (L) w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then l ⟨v,hv⟩ else fl v
    | .inr v => fArch (.inr v)
  let u : ∀ w : V, B w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then (y ⟨v,hv⟩ : (W) v → ℂ) ∘ (j) v else uy v
    | .inr v => uArch (.inr v)
  have hfin (v : Y) : f (.inl v.val) = l v ∧ u (.inl v.val) = (y v : (W) v.val → ℂ) ∘ (j) v.val :=
    ⟨dite_eq_left v.property,dite_eq_left v.property⟩
  have hfix : f (.inl i) = (l₁ : (G) i → ℂ) ∧ u (.inl i) = y₁ := by
    have hf : f (.inl i) = fl i := dite_eq_right hi
    have hu : u (.inl i) = uy i := dite_eq_right hi
    exact ⟨hf.trans (Function.update_self ..),hu.trans (Function.update_self ..)⟩
  have ht (v : P) (hv : v ∉ insert i Y) : f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v) := by
    have hvi : v ≠ i := fun he => hv (Finset.mem_insert.mpr (Or.inl he))
    have hvY : v ∉ Y := fun h => hv (Finset.mem_insert_of_mem h)
    have hf : f (.inl v) = fl v := dite_eq_right hvY
    have hu : u (.inl v) = uy v := dite_eq_right hvY
    exact ⟨hf.trans (Function.update_of_ne hvi ..),hu.trans (Function.update_of_ne hvi ..)⟩
  refine ⟨f,u,?_,hfix.1,hfix.2,fun _ => ⟨rfl,rfl⟩,ht,fun v => ⟨l v,y v,(hfin v).1,(hfin v).2,
    (hy v).2.2.2.2.2⟩⟩
  have hsel (v : P) (hv : v ∈ insert i Y) : C.LocalTest (.inl v) (f (.inl v)) (u (.inl v)) ∧
      IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · rw [hfix.1,hfix.2]
      exact ⟨h₁,l₁.property.1,hy₁⟩
    · let k : Y := ⟨v,hv⟩
      rw [(hfin k).1,(hfin k).2]
      exact ⟨(hy k).1,(hy k).2.1,(hy k).2.2.1⟩
  have hout : C.HasOutsideUnits (insert i Y) ((fc) f) ((uc) u) := by
    intro v
    unfold kpTensorCentralAverages
    rw [(ht _ v.property).1,(ht _ v.property).2]
    exact h v
  refine ⟨C.tensorFactors_of_tail f u ?_ ?_,?_,hout,⟨⟨⟨?_,?_⟩,?_⟩,?_⟩⟩
  · rintro (v|v)
    · by_cases hv : v ∈ insert i Y
      · exact (hsel v hv).1
      rw [(ht v hv).1,(ht v hv).2]
      simpa only [one_smul] using C.localTest_smul (.inl v) (h ⟨v,hv⟩).choose 1 1
    exact hinf v
  · have hfin : (Sum.inl '' (↑(insert i Y) : Set P) ∪ Set.range Sum.inr : Set V).Finite :=
      ((insert i Y).finite_toSet.image _).union (Set.finite_range _)
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    cases w with
    | inr v => exact (hw (Or.inr ⟨v,rfl⟩)).elim
    | inl v => exact ht v (fun hv => hw (Or.inl ⟨v,hv,rfl⟩))
  · intro v
    by_cases hv : v ∈ insert i Y
    · exact (hsel v hv).2
    rw [(ht v hv).1,(ht v hv).2]
    exact ⟨(kpTraceLinearTailUnit_test v).1,(C.tameUnit_test v (h ⟨v,hv⟩).choose).1⟩
  · intro v hv
    let k : Y := ⟨v,hv⟩
    dsimp only [kpTensorCentralAverages]
    rw [(hfin k).1,(hfin k).2]
    exact (hy k).2.2.2.1
  · intro v hv
    by_cases hvi : v = i
    · subst v
      dsimp only [kpTensorCentralAverages]
      rw [hfix.1,hfix.2]
      exact horb
    exact IsTameUnitPair.finiteMatch C v (hout ⟨v,by simp [hvi,hv]⟩) ho hr
  · exact MatchesAtInfinity.congr C hm (fun _ => ⟨rfl,rfl⟩)
  · obtain ⟨v,hv⟩ := he
    refine ⟨v.val,v.property,?_⟩
    dsimp only [kpTensorCentralAverages]
    rw [(hfin v).1,(hfin v).2]
    exact (hy v).2.2.2.2.1 hv

end KPTraceCoverData
end Langlands.KazhdanPatterson
