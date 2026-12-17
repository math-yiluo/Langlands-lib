import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspWeak
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearAuxiliary

/-! # Detecting finite pairs with a separate place of orbital matching -/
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

/-- Local data for a nonzero ordinary trace after tensor assembly. At `a`
only matching of orbital integrals is required and the two functions must
be supercusp forms. Away from `a` matching is pointwise. At `b` the central
averages are supported on the regular elliptic set. -/
def HasDetectingLocalPair (a b : Global.FinitePlace K)
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    {A : Type} [AddCommGroup A] [Module ℂ A] (π : Representation ℂ G A) (hπ : IsAdmissible π) : Prop :=
  ∀ [MeasurableSpace (Subgroup.center G)] [BorelSpace (Subgroup.center G)]
    [MeasurableSpace (Subgroup.center B)] [BorelSpace (Subgroup.center B)]
    (m : Measure (Subgroup.center G)) (p : Measure (Subgroup.center B))
    [m.IsHaarMeasure] [p.IsHaarMeasure],
  ∃ (μ : Measure G) (_ : μ.IsHaarMeasure) (l : SchwartzBruhat G) (y : B → ℂ),
    let f := centerAverage m ((ξ) χ) l
    let g := centerAverage p ((η) Ω) y
    Character.distribution μ π hπ l ≠ 0 ∧ C.LocalTest w l y ∧ IsLocallyConstant y ∧
    (v = a → kpTraceFiniteMatch C v f g ∧ kpTraceLinearSupercusp («F» := F) l ∧
      ∃ S : LocalSplitData (projection T), C.HasCoverCuspFactor v S y) ∧
    (v ≠ a → IsKPPowerMatch hn κ H c f (g ∘ C.traceLocalEquiv v)) ∧
    (v = b → IsEllipticSupported f ∧ ∀ x, g x ≠ 0 → IsRegularElliptic x.right)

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
/-- An auxiliary discrete series component gives a nonzero target trace
on a test supported over regular elliptic powers. -/
theorem exists_detectingEllipticPower (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hs : HasKPAuxiliaryDiscreteSeries v (e v) R) :
    letI := (S v).topology
    haveI := (S v).isTopologicalGroup
    haveI := (S v).t2Space
    haveI := (S v).locallyCompactSpace
    haveI := (S v).totallyDisconnectedSpace
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (ν : Measure W) [ν.IsHaarMeasure] (hρ : IsAdmissible (ρ v)),
    ∃ f : SchwartzBruhat W, Function.support f ⊆ kpEllipticPowerLocus T ∧
      Character.distribution ν (ρ v) hρ f ≠ 0 := by
  let := (S v).topology
  have := (S v).isTopologicalGroup
  have := (S v).t2Space
  have := (S v).locallyCompactSpace
  have := (S v).totallyDisconnectedSpace
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro ν haar hρ
  obtain ⟨A,_,_,τ,hc,hi,hsq⟩ := hs
  obtain ⟨i⟩ := hc.nonempty_equiv (e v) (ht v).1 hi (ht v).2.2.2.2.1
  have hsq' := (isEssentiallySquareIntegrable_iff_of_equiv i).mp hsq
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := LocalFieldTopology.t2Space F
  let := Fintype.ofFinite (rootsOfUnity n F)
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (Subgroup.center W) := borel _
  have hzB : BorelSpace (Subgroup.center W) := ⟨rfl⟩
  let ω := kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω
  have hu' (z) : ‖(ω z : ℂ)‖ = 1 := hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩
  obtain ⟨μ,hμ,_,_,hall⟩ := @exists_kpEllipticIndicatorPair F _ _ _ _ _ (r+1) n _ _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) hn
    (kpFinitePlace_rootsOfUnity_pow v) H (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (S v) _ _ (borel (Subgroup.center W)) hzB (Measure.haar : Measure Fˣ) _ ν haar εᵥ
  obtain ⟨l,f,_,hf,_,_,he,hh⟩ := hall ω hu' (I := Unit) (fun _ => ρ v) (fun _ => π v)
    (fun _ => hρ) (fun _ => hsq'.isAdmissible) (fun _ => (ht v).2) (fun _ => hsq') () Set.univ
    ⟨{()},fun _ _ => ⟨(),Finset.mem_singleton_self _,⟨Representation.Equiv.refl _⟩⟩⟩
  refine ⟨f,hf,(he ()).trans_ne (mul_ne_zero (kpTraceTransferFactor_ne_zero («F» := F) (n := n) (r+1) c)
    ((hh () (Set.mem_univ _)).trans_ne ?_))⟩
  rw [ite_eq_left ⟨Representation.Equiv.refl _⟩]
  exact one_ne_zero

include ht in
/-- Away from the place where supercusp forms are needed, construct both
tests from the target. Only the designated elliptic witness needs a discrete
series assumption. -/
theorem detectingLocalPair_of_ne (a b : Global.FinitePlace K) (ha : v ≠ a)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hΩ : Compat χ Ω) (hχ : ∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1)
    (hπ : IsAdmissible (π v)) : C.HasDetectingLocalPair v a b χ Ω (π v) hπ := by
  intro _ _ _ _ m p hm hp
  let := (S v).topology
  have := (S v).isTopologicalGroup
  have := (S v).t2Space
  have := (S v).locallyCompactSpace
  have := (S v).totallyDisconnectedSpace
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  let ν : Measure W := Measure.haar
  have hρ : IsAdmissible (ρ v) := (ht v).2.2.2.2.2.choose
  have hex : ∃ f : SchwartzBruhat W, Function.support f ⊆ kpRegularPowerLocus T ∧
      Character.distribution ν (ρ v) hρ f ≠ 0 ∧
      (v = b → Function.support f ⊆ kpEllipticPowerLocus T) := by
    by_cases hv : v = b
    · subst b
      obtain ⟨f,hf,hne⟩ := C.exists_detectingEllipticPower v e R S ρ π ht hΩ.2.2.1 hb ν hρ
      exact ⟨f,fun _ hx => ⟨(hf hx).1.1,(hf hx).2⟩,hne,fun _ => hf⟩
    · obtain ⟨f,hf,hne⟩ := C.exists_detectingRegularPower e R S ρ π ht v ν hρ
      exact ⟨f,hf,hne,fun h => (hv h).elim⟩
  obtain ⟨f,hf,hne,hell⟩ := hex
  obtain ⟨μ,hμ,s,t,hs,_,h⟩ := C.exists_cuspPowerFactors v m p (S v) ν
  obtain ⟨l,y,⟨hl,_,hy,hmatch⟩,he,_,_,htr⟩ := h χ Ω hΩ hχ f hf
  obtain ⟨l',_,rfl,_,_,hval⟩ := htr
  exact ⟨μ,hμ,l',y,(hval (ρ v) (π v) hρ hπ (ht v).2.2).trans_ne (mul_ne_zero hs hne),
    hl,hy,fun h => (ha h).elim,fun _ => hmatch,fun h => he (hell h)⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
