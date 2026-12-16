import Langlands.Covering.KazhdanPatterson.AdelicLevelNeighborhoods
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Finite ramification on the full centre of the adelic cover -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson
open Filter
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

/-- The character of the full centre is trivial on all central elements of
the lifted product of levels away from `S`. -/
def IsTrivialOnLiftedCentreAway (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ) (S : Set ι) : Prop :=
  ∀ z : Subgroup.center D.cocycle.Extension, z.val ∈ D.liftedLevelAway S → Ω z = 1

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension] [Nonempty ι]

/-- A continuous character has finite ramification on the lifted centre. -/
theorem exists_finset_trivialOnLiftedCentre (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ)
    (hΩ : letI := D.adelicTopology
          Continuous Ω) :
    ∃ S : Finset ι, D.IsTrivialOnLiftedCentreAway Ω S := by
  let := D.adelicTopology
  let O : Set (Subgroup.center D.cocycle.Extension) := {z | ‖(Ω z : ℂ) - 1‖ < (1 / 2 : ℝ)}
  have hopen : IsOpen O :=
    isOpen_lt ((Units.continuous_val.comp hΩ).sub continuous_const).norm continuous_const
  obtain ⟨U, hU, hUO⟩ := isOpen_induced_iff.mp hopen
  have h1 : (1 : D.cocycle.Extension) ∈ U := by
    have h : (1 : Subgroup.center D.cocycle.Extension) ∈ O := by simp [O]
    rwa [← hUO] at h
  obtain ⟨S, hS⟩ := D.exists_finset_liftedLevelAway_subset_of_mem_nhds_one (hU.mem_nhds h1)
  refine ⟨S, fun z hz => ?_⟩
  apply Units.ext
  apply Langlands.complex_eq_one_of_forall_norm_pow_sub_one_lt
  intro n
  have h : z ^ n ∈ O := by
    rw [← hUO]
    exact hS ((D.liftedLevelAway S).pow_mem hz n)
  simpa [O] using h

omit [∀ i, TopologicalSpace (D.localCocycle i).Extension] [Nonempty ι] in
theorem localEmbedding_mem_liftedLevelAway [DecidableEq ι] {S : Set ι} {i : ι} (hi : i ∉ S)
    {g : (D.localCocycle i).Extension} (hg : g ∈ D.liftedLevel i) :
    D.localEmbedding i g ∈ D.liftedLevelAway S := by
  refine D.mem_liftedLevelAway_iff.mpr
    ⟨RestrictedProduct.mulSingle D.liftedLevel i g, fun j => ?_, fun j hj => ?_, rfl⟩
  · by_cases h : j = i
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ h]
      exact (D.liftedLevel j).one_mem
  · exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h => hi (h ▸ hj))

end RestrictedProductCocycleData

namespace KPTraceCoverData
open Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)

private theorem embedding_eq_of_comp {A B L P : Type} [Group A] [Group B] [Group L] [Group P]
    (e : A ≃* B) (f : L ≃* B) (ι : A →* P) (j : B →* P) (he : ∀ y, j y = ι (e.symm y))
    (x : L) : (j.comp f.toMonoidHom) x = ι ((f.trans e.symm) x) := he _

private theorem twisted_mem_level (v : Global.FinitePlace K)
    (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    {S : Set (KTheory.NumberFieldPlace K)} (hout : Sum.inl v ∉ S)
    (x : (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension)
    (hx : x ∈ (C.tameSplit v hv).lift.range) :
    kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs x ∈ C.datum.liftedLevelAway S := by
  have he : kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs x =
      C.datum.localEmbedding (.inl v) (C.traceLocalEquiv v x) :=
    embedding_eq_of_comp (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ) (C.datum.localEmbedding (.inl v))
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceAdelicEmbedding_apply hζ c C.hc C.ρ C.hJ C.s C.hs v) x
  rw [he]
  exact C.datum.localEmbedding_mem_liftedLevelAway hout ((C.traceLocalEquiv_level v hv x).mpr hx)

/-- The local central character in twisted coordinates is unramified on the
lifted integral subgroup at almost every finite place. -/
theorem eventually_trivialOnTameCentre (hΩ : letI := C.topology
                                            letI := C.datum.adelicTopology
                                            Continuous Ω) :
    ∀ᶠ v : Global.FinitePlace K in cofinite,
      ∃ hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
      ∀ z : Subgroup.center (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension,
        z.val ∈ (C.tameSplit v hv).lift.range →
        kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω z = 1 := by
  let := C.topology
  obtain ⟨S, hS⟩ := C.datum.exists_finset_trivialOnLiftedCentre Ω hΩ
  have hco : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K)
      cofinite cofinite := Sum.inl_injective.tendsto_cofinite
  filter_upwards [hco.eventually (eventually_kpNumberFieldTamePlaces n),
    hco.eventually S.finite_toSet.compl_mem_cofinite] with v hv hout
  refine ⟨hv, fun z hz => ?_⟩
  exact hS ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩
    (C.twisted_mem_level v hv hout z.val hz)

end KPTraceCoverData
end Langlands.KazhdanPatterson
