import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Analysis.WeakHolomorphicRemovableSingularity

/-! # Scalar comparisons and weak holomorphy after local regularization -/

noncomputable section

open Set Filter Topology
open scoped Manifold

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {n : ℕ}

/-- Local meromorphic data determine a scalar observation on any open set where the
observation is continuous, by comparison with a meromorphic function on a common open set. -/
theorem eqOn_of_localMeromorphicData {f g : (Fin n → ℂ) → ℂ} {S O D : Set (Fin n → ℂ)}
    (hf : ∀ s, HasLocalMeromorphicData (fun _ : Unit => f) s)
    (hg : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) g S)
    (hO : IsOpen O) (hOne : O.Nonempty) (hag : EqOn f g O)
    (hD : IsOpen D) (hc : ContinuousOn f D) :
    EqOn f g (D ∩ S) := by
  obtain ⟨U, hU⟩ := exists_isMeromorphicOn_of_local hf
  have hmer := hU ()
  have heq := hmer.eq_of_eqOn_isOpen hg hO hOne (fun _ hs _ _ => hag hs)
  have ho : IsOpen (D ∩ S) := hD.inter hg.1
  refine EqOn.of_subset_closure (s := (D ∩ S) ∩ U) (t := D ∩ S)
    (fun s hs => heq s hs.2 hs.1.2) (hc.mono inter_subset_left)
    ((differentiableOn_of_isHolomorphicOn hg.2.2.1).continuousOn.mono inter_subset_right)
    inter_subset_left ?_
  intro s hs
  exact ho.inter_closure ⟨hs, hmer.2.1 s⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {ι : Type*}

/-- If the observations of a meromorphic chart agree after scalar multiplication with a
pointwise holomorphic family, they are represented near each point by a weakly holomorphic
family in the chart's space. It agrees with the scalar multiple on the original good set. -/
def IsMeromorphicOn.RegularizedObservations {W : TopologicalSpace.Opens (Fin n → ℂ)}
    (f : W → V) (D : Set W) (obs : ι → V →L[ℂ] ℂ)
    (Ω : Set (Fin n → ℂ)) (q : (Fin n → ℂ) → ℂ) (Φ : (Fin n → ℂ) → ι → ℂ)
    (s₀ : Fin n → ℂ) : Prop :=
  ∃ W' ⊆ (W : Set (Fin n → ℂ)) ∩ Ω, IsOpen W' ∧ s₀ ∈ W' ∧ ∃ v : (Fin n → ℂ) → V,
    (∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (v s)) W') ∧
    (∀ s ∈ W', ∀ i, obs i (v s) = Φ s i) ∧
    ∀ t ∈ D, (t : Fin n → ℂ) ∈ W' → v t = q t • f t

theorem IsMeromorphicOn.exists_regularizedObservations
    (htaylor : ∀ (U : Set ℂ) (f : ℂ → V), IsOpen U →
      (∀ ℓ : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun t => ℓ (f t)) U) →
      ∀ (m : ℕ), ∀ z ∈ U, ∃ w : V, ∀ ℓ : V →L[ℂ] ℂ, ℓ w = iteratedDeriv m (fun t => ℓ (f t)) z)
    (obs : ι → V →L[ℂ] ℂ) (hsep : ∀ w : V, (∀ i, obs i w = 0) → w = 0)
    {W : TopologicalSpace.Opens (Fin n → ℂ)} {f : W → V} {D : Set W}
    (hf : IsMeromorphicOn 𝓘(ℂ, Fin n → ℂ) f D)
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {q : (Fin n → ℂ) → ℂ} (hq : DifferentiableOn ℂ q Ω)
    {Φ : (Fin n → ℂ) → ι → ℂ} (hΦ : ∀ i, DifferentiableOn ℂ (fun s => Φ s i) Ω)
    (hagree : ∀ t ∈ D, (t : Fin n → ℂ) ∈ Ω → ∀ i, q t * obs i (f t) = Φ t i)
    {s₀ : Fin n → ℂ} (hs₀W : s₀ ∈ W) (hs₀Ω : s₀ ∈ Ω) :
    IsMeromorphicOn.RegularizedObservations f D obs Ω q Φ s₀ := by
  obtain ⟨_, hDd, -, hloc⟩ := hf
  obtain ⟨W₀, hW₀o, hW₀c, hsW₀, g, h, hg, ⟨s₁, hs₁W₀, hgs₁⟩, hh, hgh⟩ := hloc ⟨s₀, hs₀W⟩
  have hopen : ∀ {S : Set W}, IsOpen S → IsOpen (Subtype.val '' S) := fun hS =>
    W.isOpen.isOpenMap_subtype_val _ hS
  let U : Set (Fin n → ℂ) := Subtype.val '' W₀ ∩ Ω
  have hUo : IsOpen U := (hopen hW₀o).inter hΩ
  have hs₀U : s₀ ∈ U := ⟨⟨_, hsW₀, rfl⟩, hs₀Ω⟩
  have hgd : DifferentiableOn ℂ (extendOpens g) (Subtype.val '' W₀) :=
    differentiableOn_extendOpens hW₀o hg
  let num (s : Fin n → ℂ) := q s • extendOpens h s
  have hnum (test : V →L[ℂ] ℂ) : DifferentiableOn ℂ (fun s => test (num s)) U := by
    simp only [num, map_smul, smul_eq_mul]
    refine (hq.mono inter_subset_right).mul
      ((differentiableOn_extendOpens hW₀o (hh test)).mono inter_subset_left |>.congr ?_)
    rintro _ ⟨⟨t, -, rfl⟩, -⟩
    rw [extendOpens_coe, extendOpens_coe]
  have hdne : ¬ extendOpens g =ᶠ[𝓝 s₀] 0 := by
    intro h0
    have hz := eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hgd (hopen hW₀o)
      (hW₀c.isPreconnected.image _ continuous_subtype_val.continuousOn) ⟨_, hsW₀, rfl⟩ h0
    have h1 := hz ⟨s₁, hs₁W₀, rfl⟩
    rw [extendOpens_coe] at h1
    exact hgs₁ h1
  have hcl : U ⊆ closure (U ∩ Subtype.val '' D) := by
    rintro s hs
    obtain ⟨⟨t, ht, rfl⟩, htΩ⟩ := hs
    exact hUo.inter_closure ⟨⟨⟨t, ht, rfl⟩, htΩ⟩,
      image_closure_subset_closure_image continuous_subtype_val ⟨t, hDd t, rfl⟩⟩
  have heq : ∀ s ∈ U, ∀ i, obs i (num s) = extendOpens g s * Φ s i := by
    intro s hs i
    refine EqOn.of_subset_closure (s := U ∩ Subtype.val '' D) (t := U)
      (f := fun s => obs i (num s)) (g := fun s => extendOpens g s * Φ s i)
      ?_ (hnum (obs i)).continuousOn
      ((hgd.mono inter_subset_left).mul ((hΦ i).mono inter_subset_right)).continuousOn
      inter_subset_left hcl hs
    rintro _ ⟨hsU, ⟨t, htD, rfl⟩⟩
    obtain ⟨t', ht'W₀, htt'⟩ := hsU.1
    obtain rfl := Subtype.val_injective htt'
    simp only [num, extendOpens_coe, ← hgh t' ⟨htD, ht'W₀⟩, map_smul, smul_eq_mul]
    rw [mul_left_comm, hagree t' htD hsU.2 i]
  obtain ⟨W', hW'U, hW'o, hs₀W', v, hv, hvobs, -⟩ :=
    exists_weaklyHolomorphic_of_mul_eq_observation htaylor obs hsep hUo hs₀U
      (hgd.mono inter_subset_left) hdne hnum (fun i => (hΦ i).mono inter_subset_right) heq
  refine ⟨W', fun s hs => ?_, hW'o, hs₀W', v, hv, hvobs, fun t htD htW' => ?_⟩
  · obtain ⟨⟨t, -, rfl⟩, hsΩ⟩ := hW'U hs
    exact ⟨t.2, hsΩ⟩
  · rw [← sub_eq_zero]
    refine hsep _ fun i => ?_
    rw [map_sub, hvobs _ htW' i, map_smul, smul_eq_mul, hagree t htD (hW'U htW').2 i, sub_self]

end Langlands.Analysis.Meromorphic
