import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarRigidity
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearSpectrum

/-! # A reduction of fixed-centre lifting to bounds for orthogonal pairs -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => HeightOneSpectrum (𝓞 K)
local notation "F" => fun v => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped Classical
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (v : P) : MeasurableSpace (GeneralLinear (r+1) ((F) v)) := borel _
private local instance (v : P) : BorelSpace (GeneralLinear (r+1) ((F) v)) := ⟨rfl⟩

variable {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  (e : ∀ v : HeightOneSpectrum (𝓞 K), FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
  (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
    algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
  (R : CuspidalOperatorRealization K r)
  (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R) (hs : IsCuspidalRealizationSphericalAtInfinity R)
  (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
  (hr : 0 < r) (hne : δ ≠ 0) (hχ : R.HasCentralCharacter χ)
  (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
open Filter
local notation "Ell" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property
local notation "Lift" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)

/-- A lift at all finite places, unique among weak lifts with elliptic
components at the indicated pair. Equality is equality of subspaces. -/
def HasUniqueFiniteLift (Ω : Z →* ℂˣ) (a b : P) : Prop :=
  ∃ J : Submodule ℂ (Lp ℂ 2 δ), IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J ∧
    HasKPCentralAction δ hδ Ω J ∧ (∀ v, (Lift) v δ hδ R J) ∧
    ∀ Y, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val Y → HasKPCentralAction δ hδ Ω Y →
      (∀ᶠ v in cofinite, (Lift) v δ hδ R Y) → (Ell) a δ hδ Y → (Ell) b δ hδ Y → Y = J

/-- Extend a spanning family of competitors to a sector expansion. If
that expansion contains a full lift, the first bound gives uniqueness
in the whole automorphic Hilbert space. -/
theorem uniqueFiniteLift_of_expansion {a b : P} (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hm : C.HasStarMultiplicityBound hδ e R Ω a b)
    {A : Set (Submodule ℂ (Lp ℂ 2 δ))} (hA : C.IsNearSpectrum e R a b Ω hδ A)
    (hl : ∀ X : Set (Submodule ℂ (Lp ℂ 2 δ)), IsKPSectorExpansion hδ C.ε.val Ω X →
      ∃ i : X, ∀ v, (Lift) v δ hδ R i.val) : C.HasUniqueFiniteLift hδ e R Ω a b := by
  unfold IsNearSpectrum at hA
  obtain ⟨X,hX,hAX⟩ := IsKPDiscreteFamily.exists_sectorExpansion
    («P» := fun J => (Ell) a δ hδ J ∧ (Ell) b δ hδ J ∧ ∀ᶠ v in cofinite, (Lift) v δ hδ R J) hA
  obtain ⟨i,hi⟩ := hl X hX
  obtain ⟨hd,hz⟩ := hX.1 _ i.property
  have hea := C.elliptic_of_auxiliary_lift a hδ e R ha (hi a)
  have heb := C.elliptic_of_auxiliary_lift b hδ e R hb (hi b)
  have hmem : i.val ∈ A := by
    rw [hAX]
    exact ⟨i.property,hea,heb,Eventually.of_forall hi⟩
  have hwi : C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} i.val := by
    refine ⟨⟨⟨hd,hz,Eventually.of_forall hi⟩,fun v _ => hi v⟩,?_⟩
    intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    exact C.star_of_elliptic v hδ hu hd hz heb
  let k : A := ⟨i.val,hmem⟩
  have single (j : A) : j = k := by
    obtain ⟨hj,zj,hja,hjb,hjc⟩ := hA.1 _ j.property
    have hsub : A ⊆ X := by
      rw [hAX]
      exact fun _ hx => hx.1
    have hjX := hsub j.property
    have heq := HasStarMultiplicityBound.eq C hδ e R hm hX i ⟨j.val,hjX⟩ hwi ⟨hj,zj,hjc⟩ hja
      (C.star_of_elliptic b hδ hu hj zj hjb)
    exact Subtype.ext (congrArg (fun t : X => t.val) heq.symm)
  refine ⟨i.val,hd,hz,hi,?_⟩
  intro Y hy hyz hyc hya hyb
  exact hA.eq_of_single (R := fun _ => True) (fun _ _ _ _ _ => trivial)
    k (fun j _ => single j) Y hy ⟨hyz,hya,hyb,hyc⟩ trivial

variable [IsFiniteMeasure δ]
include he heK hR hs hmet hr hne hχ hΩ

/-- Over a totally complex field, two orthogonality bounds and finite
character lifts suffice for a full lift in every sector expansion. -/
theorem full_in_expansion_of_starBounds [IsTotallyComplex K]
    (a b w : P) (hab : b ≠ a) (haw : w ≠ a) (hw : w ≠ b)
    (hc : HasKPSupercuspidalSource a (e a) R)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R) (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    (hd : HasKPAuxiliaryDiscreteSeries w (e w) R)
    (mb : C.HasStarMultiplicityBound hδ e R Ω a b) (mw : C.HasStarMultiplicityBound hδ e R Ω a w)
    (hl : C.HasFiniteCharacterLifts e R Ω)
    (X : Set (Submodule ℂ (Lp ℂ 2 δ))) (hX : IsKPSectorExpansion hδ C.ε.val Ω X) :
    ∃ i : X, ∀ v, (Lift) v δ hδ R i.val := by
  choose S E gE mE V gV mV ρ π₀ ht using hl
  obtain ⟨U,_,_,π,h⟩ := C.exists_sectorModels hX S
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  let ν : ∀ v : P, Measure ((W) v) := fun _ => Measure.haar
  have : ∀ v, (ν v).IsHaarMeasure := fun v => by unfold ν; infer_instance
  have hπ := fun j v => (h j v).1
  have hρ : ∀ v, IsAdmissible (ρ v) := fun v => (ht v).2.2.2.2.2.choose
  have hp := C.eventually_orbitalProducts hδ e he heK R hR hs hmet a b hab hc
    (Nat.succ_le_succ hr) hne hχ hΩ hX S π h ρ π₀ ht ν hπ hρ
  have listed (v : P) (hv : v ≠ a) (hdv : HasKPAuxiliaryDiscreteSeries v (e v) R) :=
    HasSectorOrbitalProducts.listed C e R S ρ π₀ ht hδ π h hX hΩ.2.2.1 a v hv hdv ν hπ hρ hp
  obtain ⟨i,_,hi⟩ := HasListedWeakLifts.full C e R hδ π hX hΩ.2.2.1 hw ha hd mb mw
    (listed b hab hb) (listed w haw hd)
  exact ⟨i,hi⟩

/-- The three auxiliary places give the global conclusion over totally
complex fields assuming local existence and the two bounds. -/
theorem uniqueFiniteLift_of_starBounds [IsTotallyComplex K]
    (u : Fin 3 → P) (hu : Function.Injective u)
    (haux : ∀ i, ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
      (τ : Representation ℂ (GeneralLinear (r+1) ((F) (u i))) A),
      IsCuspidalRealizationLocalComponent R (u i)
        (τ.comp (Matrix.GeneralLinearGroup.map (e (u i)).toRingHom)) ∧
      τ.IsIrreducible ∧ JacquetLanglands.IsEssentiallySquareIntegrable τ ∧
      (i = 0 → GeneralLinear.IsSupercuspidal τ))
    (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (mb : C.HasStarMultiplicityBound hδ e R Ω (u 0) (u 1))
    (mw : C.HasStarMultiplicityBound hδ e R Ω (u 0) (u 2)) :
    C.HasUniqueFiniteLift hδ e R Ω (u 0) (u 1) := by
  have ha : HasKPSupercuspidalSource (u 0) (e (u 0)) R := by
    obtain ⟨A,_,_,τ,hτ,hi,_,hsc⟩ := haux 0
    exact ⟨A,_,_,τ,hτ,hi,hsc rfl⟩
  have hd (i : Fin 3) : HasKPAuxiliaryDiscreteSeries (u i) (e (u i)) R := by
    obtain ⟨A,_,_,τ,hτ,hi,hsq,_⟩ := haux i
    exact ⟨A,_,_,τ,hτ,hi,hsq⟩
  have ht (v : P) := IsKPCompatibleCentralCharacter.localTargets
    hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property hΩ hl kpGoodRegularSupport kpCharacterLocalIntegrability
    hr C.hcoeff hχ (hmet v) (he v) (heK v)
  let D := fun v => (C.exists_twistedSplitting v).some
  obtain ⟨A,_,_,_,_,hA,_⟩ := C.exists_nearSpectrum e R (u 0) (u 1) Ω D hmet ht hδ inferInstance
  apply C.uniqueFiniteLift_of_expansion hδ e R hΩ.2.2.1 (hd 0) (hd 1) mb hA
  exact C.full_in_expansion_of_starBounds hδ e he heK R hR hs hmet hr hne hχ hΩ (u 0) (u 1) (u 2)
    (hu.ne (by decide)) (hu.ne (by decide)) (hu.ne (by decide)) ha (hd 0) (hd 1) (hd 2) mb mw
    (C.finiteCharacterLifts_of_irreducibleMetic e he heK R hmet hr hχ hΩ hl)

end Langlands.KazhdanPatterson.KPTraceCoverData
