import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspArch
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest
import Langlands.Covering.KazhdanPatterson.KPSphericalOrbitalTransfer
import Langlands.Representation.Character.ProportionalSeparation

/-! # A weak lift from a single detecting cuspidal tuple -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis HarmonicAnalysis.Distribution GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "P" => Global.FinitePlace K
local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "Tw" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((Tw) v)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology

variable [CompactSpace (AdeleQuotient K)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (R : CuspidalOperatorRealization K r)
  (S : ∀ v : Global.FinitePlace K, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
  {E E₀ : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]
  [∀ v, AddCommGroup (E₀ v)] [∀ v, Module ℂ (E₀ v)]
  (ρ : ∀ v, Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension (E v))
  (π₀ : ∀ v, Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) (E₀ v))
  (ht : ∀ v, C.IsFixedCentreTarget v e R (S v) Ω (ρ v) (π₀ v))

include ht in
/-- At each finite place the local target detects a test supported above regular powers. -/
theorem exists_detectingRegularPower (v : P) :
    letI := (S v).topology
    haveI := (S v).isTopologicalGroup
    haveI := (S v).t2Space
    haveI := (S v).locallyCompactSpace
    haveI := (S v).totallyDisconnectedSpace
    letI : MeasurableSpace ((W) v) := borel _
    haveI : BorelSpace ((W) v) := ⟨rfl⟩
    ∀ (ν : Measure ((W) v)) [ν.IsHaarMeasure] (hρ : IsAdmissible (ρ v)),
    ∃ f : SchwartzBruhat ((W) v), Function.support f ⊆ kpRegularPowerLocus ((Tw) v) ∧
      Character.distribution ν (ρ v) hρ f ≠ 0 := by
  let := (S v).topology
  have := (S v).isTopologicalGroup
  have := (S v).t2Space
  have := (S v).locallyCompactSpace
  have := (S v).totallyDisconnectedSpace
  let : MeasurableSpace ((W) v) := borel _
  have : BorelSpace ((W) v) := ⟨rfl⟩
  intro ν haar hρ
  obtain ⟨f,hf⟩ := CharacterSeparation.exists_distribution_ne_zero ν hρ (ht v).2.2.1
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨g,hg,htr⟩ := @exists_kpFreePowerTest (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    (Or.inr rfl) (Nat.succ_pos r) c (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (S v) ν haar (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) Unit _ (fun _ => E v) _ _
    (fun _ => ρ v) (fun _ => hρ) (fun _ => (ht v).2.2.1) (fun _ => (ht v).2.2.2.1)
    (fun _ => (ht v).2.1) f
  exact ⟨g,hg,(htr ()).trans_ne hf⟩

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)
  {X : Set (Submodule ℂ (Lp ℂ 2 δ))}
  {U : X → Global.FinitePlace K → Type} [∀ j v, AddCommGroup (U j v)] [∀ j v, Module ℂ (U j v)]

include ht in
/-- A single tuple with nonvanishing target traces selects a summand of the
sector matching outside a finite set. All its original traces stay nonzero. -/
theorem HasSectorCuspProducts.select (π : ∀ j v, Representation ℂ ((W) v) (U j v)) (Y₀ : Finset P) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hπ : ∀ j v, IsAdmissible (π j v)) (hρ : ∀ v, IsAdmissible (ρ v)),
      C.HasSectorCuspProducts hδ e R S ρ π ν hπ hρ →
    ∀ f : ∀ v : Y₀, SchwartzBruhat ((W) v.val), C.IsCuspPowerTuple Y₀ S f →
      (∀ v : Y₀, Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) →
      ∃ j : X, (∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
        C.ε.val C.ε.property e δ hδ R j.val) ∧
        ∀ v : Y₀, Character.distribution (ν v.val) (π j v.val) (hπ j v.val) (f v) ≠ 0 := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hπ hρ hp f hf hn
  obtain ⟨Y,hY,hd⟩ := ((eventually_ge_atTop Y₀).and hp).exists
  obtain ⟨d,hd⟩ := hd
  choose g hg hgn using fun v => C.exists_detectingRegularPower e R S ρ π₀ ht v (ν v) (hρ v)
  let F (v : Y) : SchwartzBruhat ((W) v.val) := if h : v.val ∈ Y₀ then f ⟨v.val,h⟩ else g v.val
  have hF (v : Y₀) : F ⟨v.val,hY v.property⟩ = f v := dite_eq_left v.property
  obtain ⟨hr,⟨a,ha⟩,⟨b,hb⟩,⟨c₀,hc₀⟩⟩ := hf
  have htr (v : Y) : Function.support (F v) ⊆ kpRegularPowerLocus ((Tw) v.val) ∧
      Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (F v) ≠ 0 := by
    dsimp only [F]
    split_ifs with h
    · exact ⟨hr ⟨v.val,h⟩,hn ⟨v.val,h⟩⟩
    · exact ⟨hg v.val,hgn v.val⟩
  have htF : C.IsCuspPowerTuple Y S F := by
    refine ⟨fun v => (htr v).1,⟨⟨a.val,hY a.property⟩,?_⟩,⟨⟨b.val,hY b.property⟩,?_⟩,
      ⟨⟨c₀.val,hY c₀.property⟩,?_⟩⟩
    · rw [hF a]; exact ha
    · rw [hF b]; exact hb
    · rw [hF c₀]; exact hc₀
  obtain ⟨j,hj,_,hjf⟩ := (hd F htF).exists_nonzero (fun v => (htr v).2)
  refine ⟨j,LiftsOutside.eventually C e R hδ hj,fun v => ?_⟩
  rw [← hF v]
  exact hjf ⟨v.val,hY v.property⟩

/-- A discrete genuine summand in the specified central sector lifting the
source outside some finite set of places. -/
def IsWeakFixedCentreLift (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (J : Submodule ℂ (Lp ℂ 2 δ)) : Prop :=
  IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J ∧ HasKPCentralAction δ hδ Ω J ∧
    ∀ᶠ v in cofinite, IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
      C.ε.val C.ε.property e δ hδ R J

include ht in
/-- Conditional weak existence in the specified central sector over a totally
complex field. The finite test tuple is independent of all auxiliary data for
the trace formula and of the exceptional set for the resulting lift. -/
theorem exists_weakLift_of_cuspPowerTuple [IsTotallyComplex K] [IsFiniteMeasure δ]
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hR : CuspidalPairPoles.IsTrivialOnSplitCentre R)
    (hs : IsCuspidalRealizationSphericalAtInfinity R)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n R v (e v))
    (hr : 2 ≤ r+1) (hn : δ ≠ 0) (hχ : R.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (Y₀ : Finset P) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    haveI : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
    haveI : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
    haveI : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
    haveI : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
    haveI : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure]
      (hρ : ∀ v, IsAdmissible (ρ v)) (f : ∀ v : Y₀, SchwartzBruhat ((W) v.val)),
      C.IsCuspPowerTuple Y₀ S f →
      (∀ v : Y₀, Character.distribution (ν v.val) (ρ v.val) (hρ v.val) (f v) ≠ 0) →
      ∃ J : Submodule ℂ (Lp ℂ 2 δ), C.IsWeakFixedCentreLift e R hδ Ω J ∧
        ∀ v : Y₀, ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℂ A)
          (τ : Representation ℂ ((W) v.val) A) (ha : IsAdmissible τ),
          C.IsSectorModel v.val (S v.val) Ω hδ J τ ∧ Character.distribution (ν v.val) τ ha (f v) ≠ 0 := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  have : ∀ v : P, IsTopologicalGroup ((W) v) := fun v => (S v).isTopologicalGroup
  have : ∀ v : P, T2Space ((W) v) := fun v => (S v).t2Space
  have : ∀ v : P, LocallyCompactSpace ((W) v) := fun v => (S v).locallyCompactSpace
  have : ∀ v : P, TotallyDisconnectedSpace ((W) v) := fun v => (S v).totallyDisconnectedSpace
  have : ∀ v : P, BorelSpace ((W) v) := fun _ => ⟨rfl⟩
  intro ν hν hρ f hf hfn
  have hF : IsKPDiscreteFamily hδ C.ε.val (fun J => HasKPCentralAction δ hδ Ω J ∧ False) ∅ :=
    ⟨fun _ h => h.elim,Set.pairwise_empty _,fun _ _ h => h.2.elim⟩
  obtain ⟨X,hX,_⟩ := IsKPDiscreteFamily.exists_sectorExpansion («P» := fun _ => False) hF
  obtain ⟨U,_,_,π,h⟩ := C.exists_sectorModels hX S
  have hπ := fun j v => (h j v).1
  have hp := C.eventually_cuspProducts hδ e he heK R hR hs hloc kpSphericalOrbitalTransfer
    hr hn hχ hΩ hX S π h ρ π₀ ht ν hπ hρ
  obtain ⟨j,hj,hjf⟩ := HasSectorCuspProducts.select C e R S ρ π₀ ht hδ π Y₀ ν hπ hρ hp f hf hfn
  obtain ⟨hj₁,hj₂⟩ := hX.1 j.val j.property
  exact ⟨j.val,⟨hj₁,hj₂,hj⟩,fun v => ⟨U j v.val,_,_,π j v.val,hπ j v.val,h j v.val,hjf v⟩⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
