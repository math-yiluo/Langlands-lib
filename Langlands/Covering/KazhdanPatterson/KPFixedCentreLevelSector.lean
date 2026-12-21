import Langlands.Covering.KazhdanPatterson.KPFixedCentreIntegralSector
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceGap

/-! # Finiteness at fixed tests in an integral sector comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 600000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open Classification (HasScalarCharacter)
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- For two specified auxiliary tests and finite lists of arbitrary tests elsewhere,
only finitely many indices contribute. -/
def HasKPFiniteTestLists {I S : Type} {G : S → Type} [∀ v, Group (G v)] [∀ v, TopologicalSpace (G v)]
    [∀ v, IsTopologicalGroup (G v)] [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)]
    [∀ v, TotallyDisconnectedSpace (G v)] [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {U : I → S → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (a b : S) (u : SchwartzBruhat (G a)) (y : SchwartzBruhat (G b)) : Prop :=
  ∀ s : ∀ v, Finset (SchwartzBruhat (G v)),
    {i | Character.distribution (μ a) (π i a) (hπ i a) u ≠ 0 ∧
      Character.distribution (μ b) (π i b) (hπ i b) y ≠ 0 ∧
      ∀ v, v ≠ a → v ≠ b → ∃ f ∈ s v, Character.distribution (μ v) (π i v) (hπ i v) f ≠ 0}.Finite

namespace KPTraceCoverData
open Global NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {S₀ : Finset (Global.FinitePlace K)}
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.val).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "T" => fun v : S₀ => kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ
local notation "E" => fun v : S₀ => ((T) v).Extension
local notation "κ" => fun v : S₀ => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.val 0 C.hc C.ρ
local notation "H" => fun v : S₀ => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.val
local notation "ε" => fun v : S₀ => kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property
local notation "D" => C.datum
local notation "Z" => Subgroup.center (D).cocycle.Extension
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
variable [∀ v : S₀, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, T2Space (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, SecondCountableTopology (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _
private local instance (v : S₀) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((E) v) := borel _
private local instance (v : S₀) : BorelSpace ((E) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((F) v)ˣ := borel _

/-- Keep the whole comparison and obtain simultaneous finiteness at fixed
lists of tests when two auxiliary factors are prescribed. -/
theorem HasIntegralSectorComparison.finiteTestLists (Ω : Z →* ℂˣ)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (S : CuspidalOperatorRealization K r) (a b : S₀) (hab : b ≠ a)
    {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μ : ∀ v, Measure ((E) v)) [∀ v, (μ v).IsHaarMeasure] [(μ a).IsMulRightInvariant]
    (m : ∀ v, Measure ((F) v)ˣ) (p : ∀ v, Measure (Subgroup.center ((E) v))) [(p a).IsHaarMeasure]
    (hpair : ∀ v, v ≠ a → HasKPPowerComparisonTests (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c ((ε) v) (m v) (p v) (ω v)) :
    let Test := fun v : S₀ => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.val)
      ((κ) v) ((H) v) c ((ε) v) (m v) (p v) (ω v) (v.val = a.val) (v.val = b.val)
    ∀ (u : Test a) {A : Type} [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ ((E) a) A),
    IsAdmissible ρ → ρ.IsIrreducible → IsKPInverseCoefficient ρ (centerAverage (p a)
      (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs a.val Ω) u.ft) →
    ∀ {L : OpenSubgroup ((E) b)} (hL : IsCompact (L : Set ((E) b))) {g : (E) b}
      {w : Subgroup.center ((E) b)} {l : ℕ}, IsKPEllipticPeriod ((T) b) L g w l →
    letI := C.topology
    ∀ {δ : Measure (KPAutomorphicQuotient D C.rationalLift)} (hδ : IsKPQuotientRightInvariant D C.rationalLift δ)
      (𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))),
    C.HasIntegralSectorComparison Ω e S a.val b.val τ hτ ω μL μ m p hδ 𝓑 →
    ∃ (J : Type) (X : J ↪ 𝓑) (d : J → ℕ) (z : ℂ), z ≠ 0 ∧
    (∀ j, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X j).val ∧
      HasKPCentralAction δ hδ Ω (X j).val ∧ C.LiftsOutside e S hδ S₀ (X j).val) ∧
    ∃ (U : J → S₀ → Type) (_ : ∀ j v, AddCommGroup (U j v)) (_ : ∀ j v, Module ℂ (U j v))
      (π : ∀ j v, Representation ℂ ((E) v) (U j v)) (hπ : ∀ j v, IsAdmissible (π j v)),
      (∀ j v, IsKPL2RightTranslationIsotypic δ hδ (π j v)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v.val c C.hc C.ρ C.hJ C.s C.hs) (X j).val ∧
        (π j v).IsIrreducible) ∧
      (∀ f : ∀ v, Test v, HasSum (fun i : Σ j, Fin (d j) =>
        z * ∏ v, Character.distribution (μ v) (π i.1 v) (hπ i.1 v) (f v).ft)
        (∏ v, Character.distribution (μL v) (τ v) (hτ v) (f v).f)) ∧
      HasKPFiniteTestLists μ (fun (i : Σ j, Fin (d j)) v => π i.1 v) (fun i v => hπ i.1 v) a b u.ft
        (TestFunction.leftTranslate g (TestFunction.subgroupIndicator L hL)) := by
  intro Test u A _ _ ρ hρ hi hu L hL g w l hper
  let := C.topology
  intro δ hδ 𝓑 h
  obtain ⟨J,X,d,z,hz,hX,U,_,_,π,hπ,hmod,hcomp⟩ := h
  refine ⟨J,X,d,z,hz,hX,U,inferInstance,inferInstance,π,hπ,hmod,hcomp,?_⟩
  let I := Σ j, Fin (d j)
  let θ := fun (v : S₀) (f : SchwartzBruhat ((E) v)) (i : I) =>
    Character.distribution (μ v) (π i.1 v) (hπ i.1 v) f
  let Φ := fun (v : S₀) (f : Test v) => θ v f.ft
  let Y := TestFunction.leftTranslate g (TestFunction.subgroupIndicator L hL)
  let η := fun v : S₀ => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v.val Ω
  have hc (v : S₀) (i : I) : HasScalarCharacter (π i.1 v) (Subgroup.center _).subtype (η v) :=
    (hX i.1).2.1.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v.val (hmod i.1 v).1 (hmod i.1 v).2
  have ha : HasKPTraceGap (Φ a u) := HasKPTraceGap.of_inverseCoefficient (μ a) (p a) hρ hi hu
    (fun i : I => π i.1 a) (fun i => hπ i.1 a) (fun i => (hmod i.1 a).2) (hc a)
  have hne : b.val ≠ a.val := fun h => hab (Subtype.ext h)
  obtain ⟨y,_,_⟩ := (hpair b hab).1 (b.val = a.val) (b.val = b.val) hne 0
    (by simp) (by simp)
  have hb : HasKPWeightedFiniteness (Φ b) (fun i => θ b Y i ≠ 0) :=
    (hpair b hab).weightedFiniteness (μ b) (fun i : I => π i.1 b) (fun i => hπ i.1 b)
      hne hL hper (η b) (hc b)
  intro s
  let R := fun v i => ∃ f ∈ s v, θ v f i ≠ 0
  let Q := fun v i => (v = a → Φ a u i ≠ 0) ∧ (v = b → θ b Y i ≠ 0) ∧ (v ≠ a → v ≠ b → R v i)
  have hfin : {i | ∀ v, Q v i}.Finite := by
    refine HasKPWeightedFiniteness.product Φ Q y ?_ ?_ hz (fun f => (hcomp f).summable)
    · intro t ht hs
      exact (hb t ht hs).subset (fun i h => ⟨h.1,h.2.2.1 rfl⟩)
    · intro v hvb
      by_cases hva : v = a
      · subst v; exact ⟨u,ha,fun i h => h.1 rfl⟩
      have hmaj : HasKPTraceMajorant (Φ v) (R v) := (hpair v hva).majorant (μ v)
        (fun i : I => π i.1 v) (fun i => hπ i.1 v) (fun he => hva (Subtype.ext he))
        (fun he => hvb (Subtype.ext he)) (s v)
      obtain ⟨f,hg,hf⟩ := hmaj
      exact ⟨f,hg,fun i h => hf i (h.2.2 hva hvb)⟩
  exact hfin.subset (fun i h v => ⟨fun _ => h.1,fun _ => h.2.1,h.2.2 v⟩)

end KPTraceCoverData
end Langlands.KazhdanPatterson
