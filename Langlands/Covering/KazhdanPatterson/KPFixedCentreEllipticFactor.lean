import Langlands.Covering.KazhdanPatterson.KPFixedCentrePrescribedTest

/-! # Detection by an averaged elliptic power factor -/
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
/-- An average of a twisted factor having the same genuine traces, up to a
scalar, as a test supported over elliptic powers. The support condition is
imposed before central averaging. -/
def IsEllipticPowerFactor (Ω : Z →* ℂˣ) (g : B → ℂ) : Prop :=
  ∃ S : LocalSplitData (projection T),
    letI := S.topology
    haveI := S.isTopologicalGroup
    haveI := S.t2Space
    haveI := S.locallyCompactSpace
    haveI := S.totallyDisconnectedSpace
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∃ (_ : MeasurableSpace (Subgroup.center B)) (_ : BorelSpace (Subgroup.center B))
      (p : Measure (Subgroup.center B)) (_ : p.IsHaarMeasure) (ν : Measure W) (_ : ν.IsHaarMeasure)
      (u y : SchwartzBruhat W) (s : ℂ),
      Function.support u ⊆ kpEllipticPowerLocus T ∧
      g = centerAverage p ((η) Ω) ((y : W → ℂ) ∘ j) ∧
      ∀ {A : Type} [AddCommGroup A] [Module ℂ A] (ρ : Representation ℂ W A) (ha : IsAdmissible ρ),
        (∀ t x, ρ (inl T t) x = ((εᵥ).val t : ℂ) • x) →
        Character.distribution ν ρ ha y = s * Character.distribution ν ρ ha u

variable [CompactSpace (AdeleQuotient K)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
  (S : ∀ v : Global.FinitePlace K, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]
  (ρ : ∀ v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (E v))
  (π : ∀ v, Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) (E₀ v))
  (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π v))

include ht in
/-- At any designated discrete series place away from the supercuspidal
place, preserve the elliptic test through the local matching construction. -/
theorem detectingEllipticPair (a b : Global.FinitePlace K) (ha : v ≠ a)
    (hv : HasKPAuxiliaryDiscreteSeries v (e v) R)
    (hΩ : Compat χ Ω) (hχ : ∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1)
    (hπ : IsAdmissible (π v)) :
    C.HasDetectingLocalPairWith v a b χ Ω (π v) hπ (C.IsEllipticPowerFactor v Ω) := by
  intro _ _ mp hpB m p hm hp
  let := (S v).topology
  have := (S v).isTopologicalGroup
  have := (S v).t2Space
  have := (S v).locallyCompactSpace
  have := (S v).totallyDisconnectedSpace
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  let ν : Measure W := Measure.haar
  have hρ : IsAdmissible (ρ v) := (ht v).2.2.2.2.2.choose
  obtain ⟨f,hf,hne⟩ := C.exists_detectingEllipticPower v e R S ρ π ht hΩ.2.2.1 hv ν hρ
  obtain ⟨μ,hμ,s,t,hs,_,h⟩ := C.exists_cuspPowerFactors v m p (S v) ν
  obtain ⟨l,y,⟨hl,_,hy,hmatch⟩,he,_,_,htr⟩ := h χ Ω hΩ hχ f (fun _ hx => ⟨(hf hx).1.1,(hf hx).2⟩)
  obtain ⟨l',y',rfl,hy',hcov,hval⟩ := htr
  refine ⟨μ,hμ,l',y,?_,(hval (ρ v) (π v) hρ hπ (ht v).2.2).trans_ne (mul_ne_zero hs hne),
    hl,hy,fun h => (ha h).elim,fun _ => hmatch,fun _ => he hf⟩
  exact ⟨S v,mp,hpB,p,hp,ν,inferInstance,f,y',t,hf,congrArg (centerAverage p ((η) Ω)) hy',hcov⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
