import Langlands.Covering.KazhdanPatterson.KPLinearParameters
import Langlands.Representation.Category.ClassInvariants

/-! # Exact exceptional sets from local fixed vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands

open MeasureTheory Global Global.FiniteAdelicGL Automorphic RestrictedTensor Unramified
open CompactSplitting CompletionPadic Filter

variable {K : Type} [Field K] [NumberField K]

/-- Change finitely many reference vectors and the set of exceptional places without
changing the represented space or the local factors. -/
def Automorphic.FiniteTensorPresentation.changeReference {n : ℕ}
    {U : FinitePlace K → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    {ρ : ∀ v, Representation ℂ (FiniteLocalGL K n v) (U v)}
    {E : Finset (FinitePlace K)} {e : ∀ v, U v}
    {he : ∀ v ∉ E, ∀ g ∈ localIntegral K n v, ρ v g (e v) = e v}
    {A : FiniteRealization K n} (P : FiniteTensorPresentation K n ρ E e he A)
    (V : Finset (FinitePlace K)) (f : ∀ v, U v)
    (hf : ∀ v ∉ V, ∀ g ∈ localIntegral K n v, ρ v g (f v) = f v)
    (hne : ∀ v ∉ V, f v ≠ 0) (h : ∀ᶠ v in cofinite, f v = e v) :
    FiniteTensorPresentation K n ρ V f hf A where
  reference_nonzero := hne
  equiv := (Representation.Equiv.mk (ρ := tensorRepresentation K n ρ V f hf)
    (σ := tensorRepresentation K n ρ E e he) (RestrictedTensor.change V E f e h)
    (fun g => RestrictedTensor.map_intertwines (fun v => (localIntegral K n v).toSubgroup)
      ρ ρ V E f e hf he (fun _ => LinearMap.id) h (fun _ _ => rfl)
      (restrictedProductEquiv K n g))).trans P.equiv

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup associatedSpectrumLocalGroup

variable [CompactSpace (AdeleQuotient K)] {r : ℕ} {V : Finset (FinitePlace K)}
  {S : CuspidalOperatorRealization K r}

namespace Automorphic.CuspidalSpectralPresentation

private theorem fixed_transfer {G U W : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] (μ : Measure G) [μ.IsHaarMeasure]
    {ρ : Representation ℂ G U} {σ : Representation ℂ G W} (hρ : IsSmooth ρ) (hσ : IsSmooth σ)
    (L : OpenSubgroup G) (hc : IsCompact (L : Set G)) (htop : isotypicPart ρ σ = ⊤)
    (h : fixedVectors σ L.toSubgroup ≠ ⊥) : fixedVectors ρ L.toSubgroup ≠ ⊥ := by
  intro hbot
  have hz (x : fixedVectors ρ L.toSubgroup) :
      Hecke.cornerAction μ ρ hρ L hc 1 x = (0 : ℂ) • x := by
    have hx : x = 0 := Subtype.ext (show (x : U) = 0 from hbot.le x.property)
    rw [hx, map_zero, smul_zero]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have he := Hecke.cornerAction_scalar_of_isotypicPart_eq_top μ ρ hρ σ hσ L hc htop 1 0 hz ⟨x, hx⟩
  rw [map_one, Module.End.one_apply, zero_smul] at he
  exact hx0 (congrArg Subtype.val he)

set_option maxHeartbeats 2400000 in
/-- A nonzero fixed vector in the whole local restriction forces one in the tensor
factor. Otherwise the spherical unit would act as zero on the whole fixed space. -/
theorem factor_fixed_ne_bot (P : CuspidalSpectralPresentation.{0, 0} S) (v : FinitePlace K)
    (h : fixedVectors (S.realization.localRepresentation v)
      (localIntegral K (r + 1) v).toSubgroup ≠ ⊥) :
    fixedVectors (P.localFactor v).representation (localIntegral K (r + 1) v).toSubgroup ≠ ⊥ := by
  have he := fixedVectors_ne_bot_iff_of_equiv (P.presentation.localComponentEquiv
    P.finiteSlice.nonzero v) (localIntegral K (r + 1) v).toSubgroup
  refine he.mpr ?_
  rw [localIntegral_eq_sphericalSubgroup K v r] at h ⊢
  let := associatedSpectrumLocalTopology (r := r) v
  let := associatedSpectrumLocalTopologicalGroup (r := r) v
  let := associatedSpectrumLocalMeasurableSpace (r := r) v
  let := associatedSpectrumLocalBorelSpace (r := r) v
  have : (sphericalHaar (padicField v) r).IsHaarMeasure := sphericalHaar_isHaar (padicField v) r
  exact fixed_transfer (sphericalHaar (padicField v) r) (P.localComponent v).isSmooth_canonical
    (S.realization.localRepresentation_isSmooth_canonical v) (sphericalOpenSubgroup (padicField v) r)
    (sphericalOpenSubgroup_isCompact (padicField v) r) (P.localComponent_isotypicPart_eq_top v) h

set_option maxHeartbeats 6500000 in
/-- An irreducible admissible factorization can be presented with exceptional set
exactly `V` if all local restrictions outside `V` have spherical vectors. -/
theorem exists_exact_level (P : CuspidalSpectralPresentation.{0, 0} S)
    (hP : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (h : ∀ v ∉ V, fixedVectors (S.realization.localRepresentation v)
      (localIntegral K (r + 1) v).toSubgroup ≠ ⊥) :
    ∃ Q : CuspidalSpectralPresentation.{0, 0} S, Q.exceptional = V ∧
      ∀ v, (Q.localComponent v).IsIrreducible ∧ (Q.localComponent v).IsAdmissible := by
  classical
  have hex (v : FinitePlace K) : ∃ x : P.localFactor v,
      (v ∉ P.tensorExceptional → x = P.reference v) ∧
      (v ∉ V → x ≠ 0 ∧ ∀ g ∈ localIntegral K (r + 1) v,
        (P.localFactor v).representation g x = x) := by
    by_cases he : v ∉ P.tensorExceptional
    · exact ⟨P.reference v, fun _ => rfl, fun _ =>
        ⟨P.presentation.reference_nonzero v he, P.reference_fixed v he⟩⟩
    by_cases hv : v ∉ V
    · obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (P.factor_fixed_ne_bot v (h v hv))
      exact ⟨x, fun a => (he a).elim, fun _ => ⟨hn, fun g hg => hx ⟨g, hg⟩⟩⟩
    exact ⟨0, fun a => (he a).elim, fun a => (hv a).elim⟩
  choose f hf using hex
  have ht : ∀ᶠ v in cofinite, f v = P.reference v := by
    filter_upwards [P.tensorExceptional.finite_toSet.compl_mem_cofinite] with v hv
    exact (hf v).1 hv
  let T := P.presentation.changeReference V f (fun v hv => ((hf v).2 hv).2)
    (fun v hv => ((hf v).2 hv).1) ht
  have hi := fun v => (P.presentation.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mp
    (hP v).1
  have ha := fun v => (P.presentation.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mp
    (hP v).2
  let Q : CuspidalSpectralPresentation.{0, 0} S :=
    { finiteSlice := P.finiteSlice
      localFactor := P.localFactor
      tensorExceptional := V
      reference := f
      reference_fixed := fun v hv => ((hf v).2 hv).2
      presentation := T
      exceptional := V
      unramified := T.unramifiedData P.finiteSlice.nonzero V (fun _ hv => hv)
        (fun v _ => hi v) (fun v _ => ha v) }
  exact ⟨Q, rfl, fun v => ⟨(T.localComponent_isIrreducible_iff P.finiteSlice.nonzero v).mpr (hi v),
    (T.localComponent_isAdmissible_iff P.finiteSlice.nonzero v).mpr (ha v)⟩⟩

end Automorphic.CuspidalSpectralPresentation

namespace KazhdanPatterson

/-- Local spherical vectors at each outside place suffice for linear support. -/
theorem kpLinearSupport_of_fixed (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (h : ∀ v ∉ V, fixedVectors (S.realization.localRepresentation v)
      (localIntegral K (r + 1) v).toSubgroup ≠ ⊥) :
    KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) := by
  obtain ⟨B, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S
  obtain ⟨P, hP⟩ := S.exists_presentation_of_finiteSlice B hI hA
  obtain ⟨Q, rfl, _⟩ := P.exists_exact_level hP h
  exact ⟨S, rfl, hS, Q.spectralSystem, fun _ hv => hv, S, Q, rfl, rfl⟩

/-! The converse uses the spectral presentation of the specified realization. -/

set_option maxHeartbeats 1600000 in
theorem kpLinearSupport_iff_fixed (S : CuspidalOperatorRealization K r)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S) :
    KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ↔
      ∀ v ∉ V, fixedVectors (S.realization.localRepresentation v)
        (localIntegral K (r + 1) v).toSubgroup ≠ ⊥ := by
  refine ⟨?_, kpLinearSupport_of_fixed hS⟩
  rintro ⟨T, he, _, s, hs, ht⟩ v hv
  rw [PositiveRankCuspidalClass.ofFixedRank_injective r he] at ht
  obtain ⟨P, rfl⟩ := (CuspidalOperatorRealization.IsoClass.hasSpectralSystem_iff S s).mp ht
  obtain ⟨x, hx⟩ := P.exists_spherical_ne_zero v (fun h => hv (hs h))
  rw [localIntegral_eq_sphericalSubgroup K v r]
  exact (Submodule.ne_bot_iff _).mpr ⟨x.val, x.property, fun h => hx (Subtype.ext h)⟩

end KazhdanPatterson
end Langlands
