import Langlands.Covering.KazhdanPatterson.KPFixedCentreExceptionalExpansion
import Langlands.Covering.KazhdanPatterson.KPFixedCentreStarBoundStatement

/-! # A spectral criterion in one orthogonal family -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global NumberField IsDedekindDomain Automorphic KTheory
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open KPTraceCoverData GeneralLinear

open Langlands.Analysis Langlands.Analysis.OperatorIdeals Filter
open scoped _root_.InnerProductSpace Classical

/-- In one complete family impose the two competitor bounds, finite
opposite types and exclusion of the exceptional trace expansion. -/
def KPFixedCentreExpansionBoundStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r' : ℕ), 0 < r' →
  ∀ (c : ℤ) (C : KPTraceCoverData hζ (r' + 1) c),
  letI := C.topology
  ∀ (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ v, Continuous (e v) ∧ Continuous (e v).symm) →
    (∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x) →
  ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), ν ≠ 0 → IsFiniteMeasure ν →
  ∀ (S : CuspidalOperatorRealization K r') (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S),
    IsCuspidalRealizationSphericalAtInfinity S →
    (∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v)) →
  ∀ (ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ),
    S.HasCentralCharacter ω → IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs
      C.rationalLift C.ε.val ω Ω →
    C.HasFiniteCharacterLifts e S Ω → C.HasMatchedSourcePowers ⟨S,hs⟩ →
  ∀ a b w : HeightOneSpectrum (𝓞 K), b ≠ a → w ≠ a → w ≠ b →
    HasKPSupercuspidalSource a (e a) S → HasKPAuxiliaryDiscreteSeries a (e a) S →
    HasKPAuxiliaryDiscreteSeries b (e b) S → HasKPAuxiliaryDiscreteSeries w (e w) S →
    ∃ 𝓑 : Set (Submodule ℂ (Lp ℂ 2 ν)),
      (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation (kpL2RightAction ν hν) X) ∧
      𝓑.Pairwise (fun X Y => X ⟂ Y) ∧
      (sSup 𝓑).topologicalClosure = discretePart (kpL2RightAction ν hν) ∧
      C.HasAtMostOneCompetitor e S hν Ω a b 𝓑 ∧ C.HasAtMostOneCompetitor e S hν Ω a w 𝓑 ∧
      C.HasFiniteDoubleTypes e S hν Ω a b w 𝓑 ∧ ¬ C.HasExceptionalExpansion e S hν Ω a b w 𝓑

/-- With finite local lifts and matched powers for real double covers, the
criterion suffices for the fixed-centre global theorem. -/
theorem KPFixedCentreExpansionBoundStatement.globalLift_of_double
    (hm : KPFixedCentreExpansionBoundStatement) (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hp : ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
      (hζ : (primitiveRoots 2 K).Nonempty) (r : ℕ), 0 < r → ¬ IsTotallyComplex K →
      ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c) (S : KPLinearIndex K r),
        IsCuspidalRealizationSphericalAtInfinity S.val → C.HasMatchedSourcePowers S) :
    KPFixedCentreIrreducibleMeticGlobalLiftStatement := by
  intro K _ _ _ n _ hζ r' hr c hc ρ J hJ s hs hcoeff hTor top grp hopen hloc ε hε e he heK
    ν hν hne hfin S hsplit hsph hmet u hu huπ D₀ σ ω Ω hω hΩ
  let C : KPTraceCoverData hζ (r' + 1) c :=
    ⟨hc, ρ, hcoeff, hTor, J, hJ, s, hs, top, grp, hopen, hloc, ⟨ε,hε⟩⟩
  have hpw : C.HasMatchedSourcePowers ⟨S,hsplit⟩ := by
    apply C.hasMatchedSourcePowers_of_double ⟨S,hsplit⟩ hsph
    intro htwo hreal
    subst n
    exact hp K hζ r' hr hreal c C ⟨S,hsplit⟩ hsph
  have hsc : HasKPSupercuspidalSource (u 0) (e (u 0)) S := by
    obtain ⟨A,_,_,τ,hτ,hi,_,hsc⟩ := huπ 0
    exact ⟨A,_,_,τ,hτ,hi,hsc rfl⟩
  have hd (i : Fin 3) : HasKPAuxiliaryDiscreteSeries (u i) (e (u i)) S := by
    obtain ⟨A,_,_,τ,hτ,hi,hsq,_⟩ := huπ i
    exact ⟨A,_,_,τ,hτ,hi,hsq⟩
  have hfl := C.finiteCharacterLifts_of_irreducibleMetic e he heK S hmet hr hω hΩ hl
  have mb := hm K n hζ r' hr c C e he heK ν hν hne hfin S hsplit hsph hmet ω Ω hω hΩ hfl hpw
    (u 0) (u 1) (u 2) (hu.ne (by decide)) (hu.ne (by decide)) (hu.ne (by decide)) hsc (hd 0) (hd 1) (hd 2)
  obtain ⟨𝓑,hB,ho,hcl,hmb,hmw,hf,hx⟩ := mb
  exact (C.uniqueFiniteLift_iff_no_expansion e S hν 𝓑 hB ho hcl hr he heK hsplit hsph hmet hpw hne hω hΩ hfl
    (u 0) (u 1) (hu.ne (by decide)) hsc (hd 0) (hd 1) (u 2) (hu.ne (by decide)) (hu.ne (by decide))
    (hd 2) hmb hmw hf).mpr hx

/-- Use the archimedean power statement only in degree two. -/
theorem KPFixedCentreExpansionBoundStatement.globalLift
    (hm : KPFixedCentreExpansionBoundStatement) (hl : KPIrreducibleMeticLocalComponentLiftStatement)
    (hp : KPTraceArchPowersStatement) : KPFixedCentreIrreducibleMeticGlobalLiftStatement := by
  apply hm.globalLift_of_double hl
  intro K _ _ _ hζ r hr _ c C S hs
  exact C.hasMatchedSourcePowers_of_archPowers hr S hs hp

namespace KPTraceCoverData
open HarmonicAnalysis HarmonicAnalysis.Distribution
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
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
variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

local notation "Ell" => fun v : P => IsKPFinitePlaceEllipticComponent hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property δ hδ
local notation "Lift" => fun v : P => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e δ hδ R

open JacquetLanglands Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped _root_.InnerProductSpace
local notation "A" => Submodule ℂ (Lp ℂ 2 δ)
local notation "ι" => fun v : P => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

variable [IsFiniteMeasure δ]

omit [CompactSpace (AdeleQuotient K)] in
/-- A detected isotypic character on elliptic powers supplies a star value. -/
theorem star_of_isotypic_test (v : P) (D : LocalSplitData (projection ((Tw) v)))
    {J : A} (hj : IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val J) (hz : HasKPCentralAction δ hδ Ω J) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace ((W) v) := borel _
    haveI : BorelSpace ((W) v) := ⟨rfl⟩
    ∀ (ν : Measure ((W) v)) [ν.IsHaarMeasure] (g : SchwartzBruhat ((W) v)),
      Function.support g ⊆ kpEllipticPowerLocus ((Tw) v) →
      kpIsotypicCharacter ν hδ ((ι) v) J g ≠ 0 → C.HasEllipticStarComponent v Ω hδ J := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace ((W) v) := borel _
  have : BorelSpace ((W) v) := ⟨rfl⟩
  intro ν hν g hg hn
  obtain ⟨U,_,_,π,had,hi,his,hu,hc,hg',_⟩ := C.exists_fixedCentreComponent v D Ω False
    (fun _ _ _ _ => True) inferInstance hj hz False.elim
  rw [kpIsotypicCharacter_eq ν had his hi] at hn
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  refine ⟨D,U,_,_,π,⟨had,hi,his,hu,hc,hg'⟩,?_⟩
  exact @hasKPEllipticStarValue_of_trace (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r+1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) (Nat.succ_pos r) c
    (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    D ν hν (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) U _ _
    π had hi hg' g hg hn

/-- The star bound makes every detected subfamily of weak lifts matching
at `a` subsingleton. This gives finiteness of opposite types. -/
theorem HasStarMultiplicityBound.finite_opposite {a v u : P}
    (hm : C.HasStarMultiplicityBound hδ e R Ω a u)
    (ha : HasKPAuxiliaryDiscreteSeries a (e a) R)
    {B : Set A} (ho : B.Pairwise (fun X Y => X ⟂ Y))
    (hw : ∀ J ∈ B, C.IsWeakFixedCentreLift e R hδ Ω J ∧ (Lift) a J) :
    C.HasFiniteOppositeTypes hδ v u B := by
  intro Dv Du μ hμ ν hν f hf
  apply Set.Finite.image
  apply Set.Subsingleton.finite
  rintro J ⟨hj,hn⟩ J' ⟨hj',hn'⟩
  by_contra hne
  obtain ⟨hwj,hl⟩ := hw _ hj
  obtain ⟨hwj',hl'⟩ := hw _ hj'
  have hsj := C.star_of_isotypic_test hδ u Du hwj.1 hwj.2.1 ν f hf hn
  have hsj' := C.star_of_isotypic_test hδ u Du hwj'.1 hwj'.2.1 ν f hf hn'
  apply hm J J' _ hwj' (C.elliptic_of_auxiliary_lift a hδ e R ha hl') hsj' (ho hj hj' hne)
  exact ⟨⟨hwj,fun y hy => (Finset.mem_singleton.mp hy).symm ▸ hl⟩,
    fun y hy => (Finset.mem_singleton.mp hy).symm ▸ hsj⟩

omit [IsFiniteMeasure δ] in
/-- A full member and a star bound give the competitor bound in the family. -/
theorem HasStarMultiplicityBound.competitors {a b : P}
    (hm : C.HasStarMultiplicityBound hδ e R Ω a b) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hb : HasKPAuxiliaryDiscreteSeries b (e b) R)
    {B : Set A} (ho : B.Pairwise (fun X Y => X ⟂ Y)) {J : A} (hj : J ∈ B)
    (hw : C.IsWeakFixedCentreLift e R hδ Ω J) (hl : ∀ v, (Lift) v J) :
    C.HasAtMostOneCompetitor e R hδ Ω a b B := by
  have hs := C.star_of_elliptic b hδ hu hw.1 hw.2.1 (C.elliptic_of_auxiliary_lift b hδ e R hb (hl b))
  have hw' : C.IsWeakLiftWithEllipticValues hδ e R Ω a {b} J :=
    ⟨⟨hw,fun v _ => hl v⟩,fun v hv => (Finset.mem_singleton.mp hv).symm ▸ hs⟩
  have eq (i : B) (hi : C.IsWeakFixedCentreLift e R hδ Ω i.val) (ea : (Ell) a i.val)
      (eb : (Ell) b i.val) : J = i.val := by
    by_contra hne
    exact hm J i.val hw' hi ea (C.star_of_elliptic b hδ hu hi.1 hi.2.1 eb) (ho hj i.property hne)
  intro i j hi hj' hia hja hib hjb
  exact Subtype.ext ((eq i hi hia hib).symm.trans (eq j hj' hja hjb))

end KPTraceCoverData

/-- The orthogonality criterion implies the criterion in one family. -/
theorem KPFixedCentreStarBoundStatement.expansionBound (hm : KPFixedCentreStarBoundStatement) :
    KPFixedCentreExpansionBoundStatement := by
  intro K _ _ _ n _ hζ r hr c C e he heK δ hδ hn hδf R hR hs hmet χ Ω hχ hΩ hl hpw
    a b w hab haw hwb hc ha hb hw
  let := C.topology
  obtain ⟨𝓑,hB,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
    (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
  have hbound := hm K n hζ r hr c C e he heK δ hδ hn hδf R hR hs hmet χ Ω hχ hΩ hl hpw
  have mb := hbound a b w hab haw hwb hc ha hb hw
  have mw := hbound a w b haw hab hwb.symm hc ha hw hb
  obtain ⟨X,hXB,hX⟩ := C.exists_sectorExpansion_subset hδ 𝓑 hB ho hd Ω
  obtain ⟨i,hi⟩ := C.full_in_expansion_of_starBoundStatement hδ e he heK R hR hs hmet hr hn hχ hΩ hm hpw
    a b w hab haw hwb hc ha hb hw hl X hX
  have hwi : C.IsWeakFixedCentreLift e R hδ Ω i.val :=
    ⟨(hX.1 _ i.property).1,(hX.1 _ i.property).2,Eventually.of_forall hi⟩
  have cmb := mb.competitors C e R hδ hΩ.2.2.1 hb ho (hXB i.property) hwi hi
  have cmw := mw.competitors C e R hδ hΩ.2.2.1 hw ho (hXB i.property) hwi hi
  refine ⟨𝓑,hB,ho,hd,cmb,cmw,?_,?_⟩
  · intro Y hY
    have hp := ho.mono (show C.doubleNonelliptic e R hδ Ω b w Y 𝓑 ⊆ 𝓑 from fun _ hj => hj.1)
    exact ⟨mw.finite_opposite C e R hδ ha hp (fun _ hj => ⟨hj.2.1,hj.2.2.1 ⟨a,hY⟩⟩),
      mb.finite_opposite C e R hδ ha hp (fun _ hj => ⟨hj.2.1,hj.2.2.1 ⟨a,hY⟩⟩)⟩
  have hfull : C.HasExactExceptions hδ Ω e R ∅ i.val :=
    ⟨hwi.1,hwi.2.1,fun v => hi v.val,fun v hv => (Finset.notMem_empty v hv).elim⟩
  exact (cmb.uniqueFiniteLift C e R hδ 𝓑 ha hb (hXB i.property) hfull hB ho hd).no_expansion C e R hδ
    haw hwb.symm ha hb

end Langlands.KazhdanPatterson
