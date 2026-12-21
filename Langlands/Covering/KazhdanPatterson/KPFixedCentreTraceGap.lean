import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspComparison

/-! # Finite support for products of local traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {I : Type*}

/-- A uniform positive lower bound on the norms of the nonzero values. -/
def HasKPTraceGap (t : I → ℂ) : Prop := ∃ b : ℝ, 0 < b ∧ ∀ i, t i ≠ 0 → b ≤ ‖t i‖

theorem HasKPTraceGap.of_nat {t : I → ℂ} (h : ∀ i, ∃ m : ℕ, t i = (m : ℂ)) :
    HasKPTraceGap t := by
  refine ⟨1,one_pos,?_⟩
  intro i hi
  obtain ⟨m,hm⟩ := h i
  have hm' : 0 < m := Nat.pos_of_ne_zero fun he => hi (by rw [hm,he,Nat.cast_zero])
  rw [hm,Complex.norm_natCast]
  exact_mod_cast hm'

/-- A selector need not be normalized. Every nonzero trace equals the
same scalar by equivalence with the representation giving the coefficient. -/
theorem HasKPTraceGap.of_inverseCoefficient {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (m : Measure (Subgroup.center G)) [m.IsHaarMeasure] {ω : Subgroup.center G →* ℂˣ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) {f : SchwartzBruhat G}
    (hf : IsKPInverseCoefficient ρ (centerAverage m ω f))
    {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (π : ∀ i, Representation ℂ G (W i)) (hπ : ∀ i, IsAdmissible (π i))
    (hir : ∀ i, (π i).IsIrreducible) (hc : ∀ i, HasScalarCharacter (π i) (Subgroup.center G).subtype ω) :
    HasKPTraceGap (fun i => Character.distribution μ (π i) (hπ i) f) := by
  have he (i : I) (h : Character.distribution μ (π i) (hπ i) f ≠ 0) :
      Character.distribution μ (π i) (hπ i) f = Character.distribution μ ρ ha f := by
    obtain ⟨e⟩ := hf.equiv_of_trace μ m hi (hir i) (hπ i) (hc i) h
    rw [Character.distribution_eq_of_equiv μ ha (hπ i) e]
  by_cases hz : Character.distribution μ ρ ha f = 0
  · exact ⟨1,one_pos,fun i h => (h ((he i h).trans hz)).elim⟩
  exact ⟨_,norm_pos_iff.mpr hz,fun i h => le_of_eq (congrArg norm (he i h).symm)⟩

theorem HasKPTraceGap.prod {S : Type*} (s : Finset S) {t : S → I → ℂ}
    (h : ∀ v ∈ s, HasKPTraceGap (t v)) : HasKPTraceGap (fun i => ∏ v ∈ s, t v i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert a s has ih =>
    obtain ⟨b,hb,hb'⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨c,hc,hc'⟩ := ih (fun v hv => h v (Finset.mem_insert_of_mem hv))
    refine ⟨b*c,mul_pos hb hc,?_⟩
    intro i hi
    simp only [Finset.prod_insert has] at hi ⊢
    rw [norm_mul]
    exact mul_le_mul (hb' i (left_ne_zero_of_mul hi)) (hc' i (right_ne_zero_of_mul hi))
      hc.le (norm_nonneg _)

/-- A test detects all required indices, and its trace has a gap at zero. -/
def HasKPTraceMajorant {T : Type*} (Φ : T → I → ℂ) (A : I → Prop) : Prop :=
  ∃ f, HasKPTraceGap (Φ f) ∧ ∀ i, A i → Φ f i ≠ 0

/-- A local finiteness criterion with arbitrary weights having a gap at zero. -/
def HasKPWeightedFiniteness {T : Type*} (Φ : T → I → ℂ) (A : I → Prop) : Prop :=
  ∀ t : I → ℂ, HasKPTraceGap t → (∀ f, Summable (fun i => t i * Φ f i)) →
    {i | t i ≠ 0 ∧ A i}.Finite

/-- At one place impose weighted finiteness and at the other places use tests
with a gap at zero. A common nonzero global scalar is harmless. -/
theorem HasKPWeightedFiniteness.product {S : Type*} [Fintype S] {T : S → Type*}
    (Φ : ∀ v, T v → I → ℂ) (A : S → I → Prop) {b : S} (y : T b)
    (hb : HasKPWeightedFiniteness (Φ b) (A b))
    (hd : ∀ v, v ≠ b → HasKPTraceMajorant (Φ v) (A v))
    {z : ℂ} (hz : z ≠ 0) (hs : ∀ f : ∀ v, T v, Summable (fun i => z * ∏ v, Φ v (f v) i)) :
    {i | ∀ v, A v i}.Finite := by
  have h (v : S) : ∃ f : T v, v ≠ b → HasKPTraceGap (Φ v f) ∧ ∀ i, A v i → Φ v f i ≠ 0 := by
    by_cases he : v = b
    · subst v; exact ⟨y,fun h => (h rfl).elim⟩
    obtain ⟨f,hf⟩ := hd v he
    exact ⟨f,fun _ => hf⟩
  choose f hf using h
  let s := Finset.univ.erase b
  let t := fun i => ∏ v ∈ s, Φ v (f v) i
  have ht : HasKPTraceGap t := HasKPTraceGap.prod s (t := fun v => Φ v (f v))
    (fun v hv => (hf v (Finset.mem_erase.mp hv).1).1)
  have hx (a : T b) : Summable (fun i => t i * Φ b a i) := by
    let g := Function.update f b a
    refine ((hs g).mul_left z⁻¹).congr fun i => ?_
    rw [inv_mul_cancel_left₀ hz,← Finset.prod_erase_mul _ _ (Finset.mem_univ b)]
    congr 1
    · apply Finset.prod_congr rfl
      intro v hv
      rw [show g v = f v from Function.update_of_ne (Finset.mem_erase.mp hv).1 _ _]
    · simp [g]
  refine (hb t ht hx).subset ?_
  intro i hi
  exact ⟨Finset.prod_ne_zero_iff.mpr fun v hv =>
    (hf v (Finset.mem_erase.mp hv).1).2 i (hi v),hi b⟩

namespace HasKPPowerComparisonTests
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]
    {hn : (n : F) ≠ 0} {κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "T" => κ.pointwiseMul (determinantTwist H c)
local notation "E" => NormalizedTwoCocycle.Extension (T)
local notation "Z" => Subgroup.center E
variable [TopologicalSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [IsTopologicalGroup (κ.pointwiseMul (determinantTwist H c)).Extension]
  [T2Space (κ.pointwiseMul (determinantTwist H c)).Extension]
  [LocallyCompactSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [TotallyDisconnectedSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [MeasurableSpace (GeneralLinear r F)] [MeasurableSpace Fˣ]
  [MeasurableSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  [BorelSpace (κ.pointwiseMul (determinantTwist H c)).Extension]
  {μ : Measure Fˣ} {ν : Measure (Subgroup.center (κ.pointwiseMul (determinantTwist H c)).Extension)}
  {ω : Fˣ →* ℂˣ} (h : HasKPPowerComparisonTests hn κ H c ε μ ν ω)
  (ν₀ : Measure (κ.pointwiseMul (determinantTwist H c)).Extension) [ν₀.IsHaarMeasure]
  {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (κ.pointwiseMul (determinantTwist H c)).Extension (V i))
  (ha : ∀ i, IsAdmissible (π i)) {p q : Prop}
local notation "Pair" => KPComparisonPair hn κ H c ε μ ν ω p q
local notation "Φ" => fun (a : Pair) i => Character.distribution ν₀ (π i) (ha i) a.ft
include h

theorem majorant (hp : ¬p) (hq : ¬q) (s : Finset (SchwartzBruhat E)) :
    HasKPTraceMajorant (Φ) (fun i => ∃ f ∈ s, Character.distribution ν₀ (π i) (ha i) f ≠ 0) := by
  obtain ⟨a,ht⟩ := h.dominating hn κ H c ε ν₀ hp hq s
  choose m hm he using fun i => ht (π i) (ha i)
  refine ⟨a,HasKPTraceGap.of_nat (fun i => ⟨m i,hm i⟩),?_⟩
  rintro i ⟨f,hf,hf'⟩
  change Character.distribution ν₀ (π i) (ha i) a.ft ≠ 0
  rw [hm]
  exact Nat.cast_ne_zero.mpr (he i f hf hf')

theorem weightedFiniteness (hp : ¬p) {K : OpenSubgroup E} (hK : IsCompact (K : Set E))
    {g : E} {z : Z} {m : ℕ} (hper : IsKPEllipticPeriod T K g z m)
    (Ω : Z →* ℂˣ) (hz : ∀ i, HasScalarCharacter (π i) (Z).subtype Ω) :
    HasKPWeightedFiniteness (Φ) (fun i => Character.distribution ν₀ (π i) (ha i)
      (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ≠ 0) := by
  rintro t ⟨b,hb,ht⟩ hs
  exact h.finite hn κ H c ε ν₀ hp hK hper π ha Ω hz hb ht hs

end HasKPPowerComparisonTests
end Langlands.KazhdanPatterson
