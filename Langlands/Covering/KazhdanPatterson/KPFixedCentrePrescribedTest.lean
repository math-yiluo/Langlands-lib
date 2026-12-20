import Langlands.Covering.KazhdanPatterson.KPFixedCentreDetectingLocal

/-! # Prescribing the covered factor of a detecting pair -/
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
  (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "W" => (T).Extension
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
open kpTraceCentreCoordinates
open TraceFormula AdelicBlockDeterminantCharacter
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r)
  (kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom) w
local notation "η" => fun Ω => kpTraceCoverRestriction D Ω w
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩

/-- A detecting pair with a condition `Q` on the covered central average,
for every choice of the two central Haar measures. -/
def HasDetectingLocalPairWith (a b : Global.FinitePlace K)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    {A : Type} [AddCommGroup A] [Module ℂ A] (π : Representation ℂ G A) (hπ : IsAdmissible π)
    (Q : (B → ℂ) → Prop) : Prop :=
  ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] [BorelSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    [m.IsHaarMeasure] [p.IsHaarMeasure],
  ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (l : SchwartzBruhat G) (y : B → ℂ),
    let f := centerAverage m ((ξ) χ) l
    let g := centerAverage p ((η) Ω) y
    Q g ∧ Character.distribution μ π hπ l ≠ 0 ∧ C.LocalTest w l y ∧ IsLocallyConstant y ∧
    (v = a → kpTraceFiniteMatch C v f g ∧ kpTraceLinearSupercusp («F» := F) l ∧
      ∃ S : LocalSplitData (projection T), C.HasCoverCuspFactor v S y) ∧
    (v ≠ a → IsKPPowerMatch hn κ H c f (g ∘ C.traceLocalEquiv v)) ∧
    (v = b → IsEllipticSupported f ∧ ∀ x, g x ≠ 0 → IsRegularElliptic x.right)

variable {a b : Global.FinitePlace K} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
    {A : Type} [AddCommGroup A] [Module ℂ A] {π : Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) A} {hπ : IsAdmissible π}

theorem HasDetectingLocalPair.with_condition (h : C.HasDetectingLocalPair v a b χ Ω π hπ)
    {Q : (B → ℂ) → Prop} (hq : ∀ g, Q g) : C.HasDetectingLocalPairWith v a b χ Ω π hπ Q := by
  intro _ _ _ _ m p _ _
  obtain ⟨μ,hμ,l,y,hly⟩ := h m p
  exact ⟨μ,hμ,l,y,hq _,hly⟩

theorem HasDetectingLocalPairWith.forget {Q : (B → ℂ) → Prop}
    (h : C.HasDetectingLocalPairWith v a b χ Ω π hπ Q) : C.HasDetectingLocalPair v a b χ Ω π hπ := by
  intro _ _ _ _ m p _ _
  obtain ⟨μ,hμ,l,y,_,hly⟩ := h m p
  exact ⟨μ,hμ,l,y,hly⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
