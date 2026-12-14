import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearSpectrum
import Langlands.Covering.KazhdanPatterson.KPFixedCentreBorelNonvanishing
import Langlands.Covering.KazhdanPatterson.KPGlobalLiftSpectrum
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof

/-! # The covered Borel quotient at almost all finite places -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory Filter
open GlobalClassFieldTheory.Reciprocity CompletionPadic Langlands.Unramified
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r + 1) c)
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r)

local instance {m : ℕ} {v : Global.FinitePlace K} (R : LocalRealization K m v) :
    AddCommGroup R.Space := Submodule.addCommGroup _

local instance {v : Global.FinitePlace K} (m : ℕ) : TopologicalSpace (FiniteLocalGL K m v) :=
  (padicField v).canonicalGeneralLinearTopology m

local notation "P" => HeightOneSpectrum (𝓞 K)
set_option hygiene false in
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ

/-- At this place every fixed-centre target of the cuspidal component
has nonzero coinvariants for the standard Borel. -/
def HasBorelTargets (v : P) : Prop :=
  ∀ (D : LocalSplitData (projection (σ v))) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (σ v).Extension V)
    (τ : Representation ℂ (GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    C.IsFixedCentreTarget v e S D Ω π τ →
      HasKPNonzeroBorelJacquet (kpFinitePlace_natCast_ne_zero v) (σ v) D π

set_option maxHeartbeats 4000000 in
/-- A single exceptional set works for all choices of local lift, prescribed
central character and splitting data. -/
theorem eventually_hasBorelTargets (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm) :
    ∀ᶠ v in cofinite, C.HasBorelTargets e S v := by
  obtain ⟨u, hu⟩ := Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0, 0} K r S
  obtain ⟨Q, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S u).mp hu
  have hout : ∀ᶠ v in cofinite, v ∉ Q.exceptional := Q.exceptional.finite_toSet.compl_mem_cofinite
  filter_upwards [hout] with v hv
  have hI : (Q.localComponent v).IsIrreducible :=
    (Q.presentation.localComponent_isIrreducible_iff Q.finiteSlice.nonzero v).mpr
      (Q.unramified.irreducible v hv)
  have hA : (Q.localComponent v).IsAdmissible :=
    (Q.presentation.localComponent_isAdmissible_iff Q.finiteSlice.nonzero v).mpr
      (Q.unramified.admissible v hv)
  let A := (Q.localComponent v).padicObject hI hA
  have hO : HasSphericalHeckeSpectrum (padicField v) A (Q.spectralSystem.eigenvalues v hv) :=
    (hasSphericalHeckeSpectrumClass_classOf _ A _).mp
      (((Q.localComponent v).hasSphericalHeckeSpectrumClass_iff hI hA _).mpr (Q.hasSpectrum v hv))
  intro D Ω V W _ _ _ _ π τ ht
  have hl := ht.2.2
  have surj : Function.Surjective (Matrix.GeneralLinearGroup.map (n := Fin (r + 1))
      (e v).toRingHom) := (generalLinearRingEquiv (r := r+1) (e v)).surjective
  have := (Clifford.isIrreducible_comp_iff_of_surjective _ surj τ).mpr hl.2.2.1
  have : (Q.localComponent v).representation.IsIrreducible := hI
  obtain ⟨φ⟩ := CompactSplitting.nonempty_equiv_of_isotypicPart_eq_top
    (τ.comp (Matrix.GeneralLinearGroup.map (e v).toRingHom)) (Q.localComponent v).representation
    (CompactSplitting.isotypicPart_eq_top_of_injective_of_eq_top _ _ _
      (S.realization.localSubspaceInclusion v _ (Q.localComponent_le_full v))
      (S.realization.localSubspaceInclusion_injective v _ (Q.localComponent_le_full v)) ht.1.2)
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have he₁ : @Continuous _ _ (padicField v).canonicalTopologicalData.topology
      (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion)) (e v) := by
    rw [← completion_topology_eq v]
    exact (he v).1
  have he₂ : @Continuous _ _ (inferInstanceAs (TopologicalSpace (HeightOneSpectrum.adicAbv K v).Completion))
      (padicField v).canonicalTopologicalData.topology (e v).symm := by
    rw [← completion_topology_eq v]
    exact (he v).2
  exact IsKPCharacterLift.borel_nontrivial_of_spherical (padicField v) (e v) he₁ he₂
    hl (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_rootsOfUnity_pow v)
    (.inr rfl) (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ 0 C.hc C.ρ C.hcoeff v)
    hO.1 φ

set_option maxHeartbeats 2400000 in
/-- The source model of the near spectrum has nonzero Borel coinvariants
at almost every finite place. -/
theorem eventually_nearSource_borel (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (a b : P) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (D : ∀ v : P, LocalSplitData (projection (σ v))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (σ v).Extension (U i v)),
      (∀ i v, C.IsNearModel e S a b Ω D hν F i v (π i v)) →
      ∀ᶠ v in cofinite, HasKPNonzeroBorelJacquet (kpFinitePlace_natCast_ne_zero v)
        (σ v) (D v) (π none v) := by
  let := C.topology
  intro ν hν F U _ _ π hπ
  filter_upwards [C.eventually_hasBorelTargets e S he] with v hv
  obtain ⟨W, _, _, τ, ht⟩ := hπ none v
  exact hv (D v) Ω (π none v) τ ht

end Langlands.KazhdanPatterson.KPTraceCoverData
