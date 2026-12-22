import Langlands.Cohomology.Profinite.OpenNormal
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Group.Compact

/-! # Continuous choices for the Shapiro construction

Kaletha, *Global rigid inner forms*, §3.5 and Appendix B. For continuous
cochains it suffices to have a normalized continuous left-equivariant
retraction. The argument generalizes the closed transversal construction
of `Langlands.Cohomology.Profinite.Coinduced.Quotient` to closed subgroups
without a normality assumption.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Topology

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]

/-- The normalized equivariant retraction associated to a choice of right coset
representatives for the image of `δ`. -/
structure ShapiroSection (δ : D →ₜ* G) where
  r : G → D
  continuous : Continuous r
  one : r 1 = 1
  equivariant : ∀ d g, r (δ d * g) = d * r g

namespace ShapiroSection

variable {δ : D →ₜ* G}

theorem retract (s : ShapiroSection δ) (d : D) : s.r (δ d) = d := by
  simpa only [mul_one, s.one] using s.equivariant d 1

variable [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- Partial selections meeting each coset of `N` in a single coset of a smaller subgroup. -/
private def selectors (N : Subgroup G) : Set (Set G) :=
  {T | IsClosed T ∧ ∃ K : Subgroup G, K ≤ N ∧
    (∀ t ∈ T, ∀ k ∈ K, t * k ∈ T) ∧ (∀ x : G, ∃ t ∈ T, (t : G ⧸ N) = x) ∧
    (∀ t ∈ T, ∀ t' ∈ T, (t : G ⧸ N) = t' → t⁻¹ * t' ∈ K)}

omit [TotallyDisconnectedSpace G] in
private theorem inter_mem (N : Subgroup G) (hN : IsClosed (N : Set G))
    {c : Set (Set G)} (hcS : c ⊆ selectors N) (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) :
    ⋂₀ c ∈ selectors N := by
  have : Nonempty c := hne.to_subtype
  choose K hKN hKmul hKex hKuniq using fun T : c => (hcS T.2).2
  refine ⟨isClosed_sInter fun T hT => (hcS hT).1, ⨅ T : c, K T, ?_, ?_, ?_, ?_⟩
  · exact (iInf_le _ (Classical.arbitrary c)).trans (hKN _)
  · intro t ht k hk
    exact Set.mem_sInter.2 fun T hT =>
      hKmul ⟨T, hT⟩ t (Set.mem_sInter.1 ht T hT) k (Subgroup.mem_iInf.1 hk ⟨T, hT⟩)
  · intro x
    have hf : IsClosed {t : G | (t : G ⧸ N) = x} :=
      isClosed_singleton.preimage QuotientGroup.continuous_mk
    have hne' : (⋂ T : c, ((T : Set G) ∩ {t | (t : G ⧸ N) = x})).Nonempty := by
      refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_
        (fun T => ((hcS T.2).1.inter hf).isCompact) (fun T => (hcS T.2).1.inter hf)
      · intro T T'
        rcases hc.total T.2 T'.2 with h | h
        · exact ⟨T, le_rfl, Set.inter_subset_inter_left _ h⟩
        · exact ⟨T', Set.inter_subset_inter_left _ h, le_rfl⟩
      · intro T
        obtain ⟨t, ht, htx⟩ := hKex T x
        exact ⟨t, ht, htx⟩
    obtain ⟨t, ht⟩ := hne'
    rw [Set.mem_iInter] at ht
    exact ⟨t, Set.mem_sInter.2 fun T hT => (ht ⟨T, hT⟩).1, (ht (Classical.arbitrary c)).2⟩
  · intro t ht t' ht' h
    exact Subgroup.mem_iInf.2 fun T =>
      hKuniq T t (Set.mem_sInter.1 ht T T.2) t' (Set.mem_sInter.1 ht' T T.2) h

private theorem transversal (N : Subgroup G) (hN : IsClosed (N : Set G)) :
    ∃ T : Set G, IsClosed T ∧ (∀ x : G, ∃ t ∈ T, (t : G ⧸ N) = x) ∧
      ∀ t ∈ T, ∀ t' ∈ T, (t : G ⧸ N) = t' → t = t' := by
  obtain ⟨T, hTmin⟩ := zorn_superset (selectors N) fun c hcS hc => by
    rcases c.eq_empty_or_nonempty with rfl | hne
    · exact ⟨Set.univ, ⟨isClosed_univ, N, le_rfl, fun _ _ _ _ => Set.mem_univ _,
        fun x => ⟨x, Set.mem_univ _, rfl⟩, fun _ _ _ _ h => QuotientGroup.eq.mp h⟩,
        fun s hs => absurd hs (Set.notMem_empty s)⟩
    · exact ⟨⋂₀ c, inter_mem N hN hcS hc hne, fun s hs => Set.sInter_subset_of_mem hs⟩
  obtain ⟨hTc, K, hKN, hKmul, hKex, hKuniq⟩ := hTmin.prop
  refine ⟨T, hTc, hKex, fun t ht t' ht' h => ?_⟩
  by_contra hne
  have hk := hKuniq t ht t' ht' h
  have hx : t⁻¹ * t' ≠ 1 := mt inv_mul_eq_one.mp hne
  have hxnhds : ({t⁻¹ * t'}ᶜ : Set G) ∈ 𝓝 (1 : G) :=
    isOpen_compl_singleton.mem_nhds (Ne.symm hx)
  obtain ⟨U, -, hU⟩ :=
    (ProfiniteCohomology.OpenNormalSubgroup.hasBasis_nhds_one (G := G)).mem_iff.mp hxnhds
  let W : Subgroup G := K ⊔ (U : Subgroup G)
  have hWopen : IsOpen (W : Set G) :=
    Subgroup.isOpen_mono le_sup_right U.toOpenSubgroup.isOpen
  have : DiscreteTopology (G ⧸ W) := QuotientGroup.discreteTopology hWopen
  let r : G ⧸ W → G ⧸ (U : Subgroup G) := fun D => ((Quotient.out D : G) : G ⧸ (U : Subgroup G))
  let T' : Set G := T ∩ {g | (g : G ⧸ (U : Subgroup G)) = r (g : G ⧸ W)}
  have hT'c : IsClosed T' :=
    hTc.inter (isClosed_eq QuotientGroup.continuous_mk
      ((continuous_of_discreteTopology (f := r)).comp QuotientGroup.continuous_mk))
  have hclass {a k : G} (hkK : k ∈ K) : ((a * k : G) : G ⧸ W) = (a : G ⧸ W) :=
    QuotientGroup.eq.mpr (by simpa using W.inv_mem (le_sup_left (b := (U : Subgroup G)) hkK))
  have hT'mem : T' ∈ selectors N := by
    refine ⟨hT'c, K ⊓ (U : Subgroup G), inf_le_left.trans hKN, ?_, ?_, ?_⟩
    · rintro a ⟨ha, har⟩ k ⟨hkK, hkU⟩
      refine ⟨hKmul a ha k hkK, ?_⟩
      have h1 : ((a * k : G) : G ⧸ (U : Subgroup G)) = (a : G ⧸ (U : Subgroup G)) :=
        QuotientGroup.eq.mpr (by simpa using (U : Subgroup G).inv_mem hkU)
      simp only [Set.mem_ofPred_eq] at har ⊢
      rw [h1, hclass hkK, har]
    · intro y
      obtain ⟨a, ha, hay⟩ := hKex y
      obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W a
      obtain ⟨k, hak, u, hu, hku⟩ := Subgroup.mem_sup_of_normal_right.mp w.2
      refine ⟨a * k, ⟨hKmul a ha k hak, ?_⟩, ?_⟩
      · simp only [Set.mem_ofPred_eq, r]
        rw [hclass hak, hw, ← hku, ← mul_assoc]
        exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hu)
      · rw [← hay]
        exact QuotientGroup.eq.mpr (by simpa using hKN hak)
    · rintro a ⟨ha, har⟩ b ⟨hb, hbr⟩ hab
      have hK := hKuniq a ha b hb hab
      have hW : (a : G ⧸ W) = b := QuotientGroup.eq.mpr (le_sup_left (b := (U : Subgroup G)) hK)
      simp only [Set.mem_ofPred_eq] at har hbr
      have : (a : G ⧸ (U : Subgroup G)) = b := by rw [har, hbr, hW]
      exact ⟨hK, QuotientGroup.eq.mp this⟩
  have hTT' : T ⊆ T' := hTmin.2 hT'mem Set.inter_subset_left
  have h1 := (hTT' ht).2
  have h2 := (hTT' ht').2
  have hW : (t : G ⧸ W) = t' := QuotientGroup.eq.mpr (le_sup_left (b := (U : Subgroup G)) hk)
  simp only [Set.mem_ofPred_eq] at h1 h2
  have : (t : G ⧸ (U : Subgroup G)) = t' := by rw [h1, h2, hW]
  exact hU (QuotientGroup.eq.mp this) rfl

variable [IsTopologicalGroup D] [CompactSpace D]

/-- A continuous injection from a compact group into a profinite group admits
a continuous normalized equivariant retraction. -/
theorem nonempty (hδ : Function.Injective δ) : Nonempty (ShapiroSection δ) := by
  let N := δ.toMonoidHom.range
  have hN : IsClosed (N : Set G) := (isCompact_range δ.continuous).isClosed
  obtain ⟨T, hTc, hex, huniq⟩ := transversal N hN
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc.isCompact
  let f : D × T → G := fun p => δ p.1 * (p.2.val)⁻¹
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, t⟩ ⟨b, u⟩ h
      change δ a * t.val⁻¹ = δ b * u.val⁻¹ at h
      have htu : t = u := by
        apply Subtype.ext
        apply huniq _ t.property _ u.property
        apply QuotientGroup.eq.mpr
        refine ⟨a⁻¹ * b, ?_⟩
        change δ (a⁻¹ * b) = _
        rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
        rw [← mul_assoc, h, inv_mul_cancel_right]
      subst u
      exact Prod.ext (hδ (mul_right_cancel h)) rfl
    · intro g
      obtain ⟨t, ht, h⟩ := hex g⁻¹
      obtain ⟨a, ha⟩ := QuotientGroup.eq.mp h.symm
      change δ a = (g⁻¹)⁻¹ * t at ha
      exact ⟨(a, ⟨t, ht⟩), show δ a * t⁻¹ = g by rw [ha, inv_inv, mul_inv_cancel_right]⟩
  have hfc : Continuous f :=
    (δ.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd).inv
  let e : D × T ≃ₜ G := hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
  let r : G → D := fun g => (e.symm g).1
  refine ⟨⟨fun g => r g * (r 1)⁻¹, (continuous_fst.comp e.symm.continuous).mul continuous_const,
    mul_inv_cancel _, ?_⟩⟩
  intro d g
  obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective g
  have he : δ d * e (a, t) = e (d * a, t) := by
    change δ d * (δ a * t.val⁻¹) = δ (d * a) * t.val⁻¹
    rw [map_mul, mul_assoc]
  simp only [r, he, e.symm_apply_apply, mul_assoc]

/-- Choose one such retraction. -/
def ofInjective (hδ : Function.Injective δ) : ShapiroSection δ :=
  Classical.choice (nonempty hδ)

end ShapiroSection

end Langlands.Endoscopy.Rigid.Global
