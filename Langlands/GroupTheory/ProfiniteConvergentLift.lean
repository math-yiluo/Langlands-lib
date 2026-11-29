import Langlands.GroupTheory.ProPCharacters
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Lifting families converging to `1` along surjections of profinite groups

Let `φ : G → H` be a continuous surjective homomorphism from a compact zero-dimensional group to
a Hausdorff topological group. Every family `z : I → H` converging to `1` along the cofinite
filter is the image of a family `y : I → G` converging to `1`. The proof applies Zorn's lemma
to lifts that converge to `1` modulo a closed subgroup of the kernel, ordered by refinement.
-/

namespace Langlands.ProP

open Filter Topology
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [ZeroDimensionalSpace G]

/-- In a compact zero-dimensional group, let `N` and `U` be closed subgroups and `W` an open
subset with `N ⊓ U ⊆ W`. Then there is an open normal subgroup `V` with `(V ⊔ N) ⊓ U ⊆ W`. -/
theorem exists_openNormalSubgroup_sup_inf_le {N U : Subgroup G} {W : Set G}
    (hN : IsClosed (N : Set G)) (hU : IsClosed (U : Set G)) (hW : IsOpen W)
    (hNUW : ((N ⊓ U : Subgroup G) : Set G) ⊆ W) :
    ∃ V : OpenNormalSubgroup G, (((V.toSubgroup ⊔ N) ⊓ U : Subgroup G) : Set G) ⊆ W := by
  have hK : IsCompact ((U : Set G) \ W) := (hU.sdiff hW).isCompact
  let F : OpenNormalSubgroup G → Set G := fun V => ((V.toSubgroup ⊔ N : Subgroup G) : Set G)ᶜ
  have hFo : ∀ V, IsOpen (F V) := fun V =>
    (Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_left V.isOpen)).isOpen_compl
  have hcov : (U : Set G) \ W ⊆ ⋃ V, F V := by
    rintro g ⟨hgU, hgW⟩
    have hgN : g ∉ N := fun h => hgW (hNUW ⟨h, hgU⟩)
    obtain ⟨V, hV⟩ := exists_openNormalSubgroup_notMem_sup hN hgN
    exact Set.mem_iUnion.mpr ⟨V, hV⟩
  have hdir : Directed (· ⊆ ·) F := by
    intro V₁ V₂
    refine ⟨V₁ ⊓ V₂, ?_, ?_⟩
    · exact Set.compl_subset_compl.mpr
        (sup_le_sup_right (inf_le_left : (V₁ ⊓ V₂).toSubgroup ≤ V₁.toSubgroup) N)
    · exact Set.compl_subset_compl.mpr
        (sup_le_sup_right (inf_le_right : (V₁ ⊓ V₂).toSubgroup ≤ V₂.toSubgroup) N)
  have : Nonempty (OpenNormalSubgroup G) :=
    ⟨{ toOpenSubgroup := ⊤, isNormal' := (⊤ : Subgroup G).normal_of_characteristic }⟩
  obtain ⟨V, hV⟩ := hK.elim_directed_cover F hFo hcov hdir
  refine ⟨V, fun g ⟨hgVN, hgU⟩ => ?_⟩
  by_contra hgW
  exact hV ⟨hgU, hgW⟩ hgVN

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]

/-- **Lifting convergent families.** Let `G` be a compact zero-dimensional group, `H` a Hausdorff
topological group and `φ : G →* H` a continuous surjective homomorphism. Every family
`z : I → H` tending to `1` along the cofinite filter lifts to a family `y : I → G` tending to
`1` along the cofinite filter. -/
theorem exists_lift_tendsto_one (φ : G →* H) (hφ : Continuous φ)
    (hsurj : Function.Surjective φ) {I : Type*} (z : I → H) (hz : Tendsto z cofinite (𝓝 1)) :
    ∃ y : I → G, (∀ i, φ (y i) = z i) ∧ Tendsto y cofinite (𝓝 1) := by
  classical
  -- admissible pairs `(N, y)`: `y` lifts `z` and converges to `1` modulo the closed subgroup `N`
  let Adm : Subgroup G × (I → G) → Prop := fun q =>
    IsClosed (q.1 : Set G) ∧ q.1 ≤ φ.ker ∧ (∀ i, φ (q.2 i) = z i) ∧
      ∀ U : Subgroup G, IsOpen (U : Set G) → q.1 ≤ U → {i | q.2 i ∉ U}.Finite
  let α := {q // Adm q}
  let NN : α → Subgroup G := fun a => a.1.1
  let Y : α → I → G := fun a => a.1.2
  have hNcl : ∀ a : α, IsClosed (NN a : Set G) := fun a => a.2.1
  have hNker : ∀ a : α, NN a ≤ φ.ker := fun a => a.2.2.1
  have hY : ∀ a : α, ∀ i, φ (Y a i) = z i := fun a => a.2.2.2.1
  have hconv : ∀ a : α, ∀ U : Subgroup G, IsOpen (U : Set G) → NN a ≤ U →
      {i | Y a i ∉ U}.Finite := fun a => a.2.2.2.2
  -- `r a b`: `b` refines `a`
  let r : α → α → Prop := fun a b => NN b ≤ NN a ∧ ∀ i, (Y a i)⁻¹ * Y b i ∈ NN a
  have rtrans : ∀ {a b c : α}, r a b → r b c → r a c := by
    intro a b c hab hbc
    refine ⟨hbc.1.trans hab.1, fun i => ?_⟩
    have := (NN a).mul_mem (hab.2 i) (hab.1 (hbc.2 i))
    simpa [mul_assoc] using this
  -- cosets shrink along refinements
  have hsub : ∀ {a b : α}, r a b → ∀ i,
      Y b i • (NN b : Set G) ⊆ Y a i • (NN a : Set G) := by
    intro a b hab i g hg
    rw [mem_leftCoset_iff] at hg ⊢
    have := (NN a).mul_mem (hab.2 i) (hab.1 hg)
    simpa [mul_assoc] using this
  have hchain : ∀ c : Set α, IsChain r c → ∃ ub, ∀ a ∈ c, r a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · -- the empty chain: a set-theoretic lift modulo the kernel
      let s : I → G := fun i => Function.surjInv hsurj (z i)
      have hs : ∀ i, φ (s i) = z i := fun i => Function.surjInv_eq hsurj _
      refine ⟨⟨(φ.ker, s), ?_, le_rfl, hs, ?_⟩, by simp⟩
      · have : (φ.ker : Set G) = φ ⁻¹' {1} := by
          ext g
          simp [MonoidHom.mem_ker]
        rw [this]
        exact isClosed_singleton.preimage hφ
      · intro U hUo hkU
        have hUc : IsClosed (U : Set G) := Subgroup.isClosed_of_isOpen U hUo
        have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hUo
        have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
        have : (U.map φ).FiniteIndex :=
          ⟨fun h0 => Subgroup.FiniteIndex.index_ne_zero (H := U)
            (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.index_map_dvd U hsurj))⟩
        have hmc : IsClosed ((U.map φ : Subgroup H) : Set H) := by
          rw [Subgroup.coe_map]
          exact (hUc.isCompact.image hφ).isClosed
        have hmo : IsOpen ((U.map φ : Subgroup H) : Set H) :=
          Subgroup.isOpen_of_isClosed_of_finiteIndex _ hmc
        have hfin : {i | z i ∉ U.map φ}.Finite :=
          Filter.mem_cofinite.mp (hz (hmo.mem_nhds (U.map φ).one_mem))
        refine hfin.subset fun i hi hzi => hi ?_
        obtain ⟨u, hu, hui⟩ := Subgroup.mem_map.mp hzi
        have hk : u⁻¹ * s i ∈ φ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hui, hs, inv_mul_cancel]
        have := U.mul_mem hu (hkU hk)
        simpa using this
    · -- a nonempty chain: intersect
      have hne : Nonempty c := ⟨⟨a₀, ha₀⟩⟩
      have hdir : ∀ a b : c, ∃ d : c, r a d ∧ r b d := by
        intro a b
        by_cases hab : (a : α) = b
        · refine ⟨b, ?_, ?_⟩
          · rw [hab]; exact ⟨le_rfl, fun i => by simp⟩
          · exact ⟨le_rfl, fun i => by simp⟩
        · rcases hc a.2 b.2 hab with h | h
          · exact ⟨b, h, le_rfl, fun i => by simp⟩
          · exact ⟨a, ⟨le_rfl, fun i => by simp⟩, h⟩
      let N₀ : Subgroup G := ⨅ a : c, NN a
      have hmemN₀ : ∀ g, g ∈ N₀ ↔ ∀ a : c, g ∈ NN a := fun g => Subgroup.mem_iInf
      have hy₀ : ∀ i, (⋂ a : c, Y a i • (NN a : Set G)).Nonempty := by
        intro i
        refine IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _ ?_ ?_ ?_ ?_
        · intro a b
          obtain ⟨d, had, hbd⟩ := hdir a b
          exact ⟨d, hsub had i, hsub hbd i⟩
        · intro a
          exact ⟨Y a i, by rw [mem_leftCoset_iff, inv_mul_cancel]; exact (NN a).one_mem⟩
        · intro a
          exact ((Homeomorph.mulLeft (Y a i)).isClosedMap _ (hNcl a)).isCompact
        · intro a
          exact (Homeomorph.mulLeft (Y a i)).isClosedMap _ (hNcl a)
      let y₀ : I → G := fun i => (hy₀ i).some
      have hy₀mem : ∀ i, ∀ a : c, (Y a i)⁻¹ * y₀ i ∈ NN a := by
        intro i a
        have := Set.mem_iInter.mp (hy₀ i).some_mem a
        rwa [mem_leftCoset_iff] at this
      have hN₀cl : IsClosed (N₀ : Set G) := by
        rw [Subgroup.coe_iInf]
        exact isClosed_iInter fun a => hNcl a
      have hN₀ker : N₀ ≤ φ.ker := (iInf_le _ ⟨a₀, ha₀⟩).trans (hNker a₀)
      have hy₀φ : ∀ i, φ (y₀ i) = z i := by
        intro i
        have h := hNker a₀ (hy₀mem i ⟨a₀, ha₀⟩)
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
        rw [← h, hY]
      have hy₀conv : ∀ U : Subgroup G, IsOpen (U : Set G) → N₀ ≤ U →
          {i | y₀ i ∉ U}.Finite := by
        intro U hUo hN₀U
        have hUc : IsCompact ((U : Set G)ᶜ) := hUo.isClosed_compl.isCompact
        obtain ⟨a, ha⟩ := hUc.elim_directed_cover (fun a : c => (NN a : Set G)ᶜ)
          (fun a => (hNcl a).isOpen_compl)
          (by
            intro g hg
            have : g ∉ N₀ := fun h => hg (hN₀U h)
            rw [hmemN₀] at this
            push Not at this
            obtain ⟨a, ha⟩ := this
            exact Set.mem_iUnion.mpr ⟨a, ha⟩)
          (by
            intro a b
            obtain ⟨d, had, hbd⟩ := hdir a b
            exact ⟨d, Set.compl_subset_compl.mpr had.1, Set.compl_subset_compl.mpr hbd.1⟩)
        have haU : NN a ≤ U := fun g hg => by
          by_contra h
          exact ha h hg
        refine (hconv a U hUo haU).subset fun i hi hYi => hi ?_
        have := U.mul_mem hYi (haU (hy₀mem i a))
        simpa using this
      refine ⟨⟨(N₀, y₀), hN₀cl, hN₀ker, hy₀φ, hy₀conv⟩, fun a ha => ?_⟩
      exact ⟨iInf_le (fun a : c => NN a) ⟨a, ha⟩, fun i => hy₀mem i ⟨a, ha⟩⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hchain rtrans
  -- a maximal pair is refined by `(N ⊓ U, y')`, so `N ≤ U` for every open normal `U`
  have hle : ∀ U : OpenNormalSubgroup G, NN m ≤ U.toSubgroup := by
    intro U
    let U' : Subgroup G := U.toSubgroup
    have hUo : IsOpen (U' : Set G) := U.isOpen
    have hUc : IsClosed (U' : Set G) := Subgroup.isClosed_of_isOpen _ hUo
    let y' : I → G := fun i =>
      if h : ∃ n ∈ NN m, Y m i * n ∈ U' then Y m i * h.choose else Y m i
    have hy'N : ∀ i, (Y m i)⁻¹ * y' i ∈ NN m := by
      intro i
      simp only [y']
      split_ifs with h
      · simpa using h.choose_spec.1
      · simp
    have hy'U : ∀ i, Y m i ∈ U' ⊔ NN m → y' i ∈ U' := by
      intro i hi
      obtain ⟨u, hu, n, hn, hun⟩ := Subgroup.mem_sup_of_normal_left.mp hi
      have h : ∃ n ∈ NN m, Y m i * n ∈ U' :=
        ⟨n⁻¹, (NN m).inv_mem hn, by rw [← hun, mul_inv_cancel_right]; exact hu⟩
      simp only [y', dite_eq_left h]
      exact h.choose_spec.2
    have hconv' : ∀ W : Subgroup G, IsOpen (W : Set G) → NN m ⊓ U' ≤ W →
        {i | y' i ∉ W}.Finite := by
      intro W hWo hW
      obtain ⟨V, hV⟩ := exists_openNormalSubgroup_sup_inf_le (hNcl m) hUc hWo hW
      have hVo : IsOpen ((V.toSubgroup ⊔ NN m : Subgroup G) : Set G) :=
        Subgroup.isOpen_mono le_sup_left V.isOpen
      have hUNo : IsOpen ((U' ⊔ NN m : Subgroup G) : Set G) :=
        Subgroup.isOpen_mono le_sup_left hUo
      refine ((hconv m _ hVo le_sup_right).union (hconv m _ hUNo le_sup_right)).subset ?_
      intro i hi
      by_contra hcon
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hcon
      apply hi
      refine hV ⟨?_, hy'U i hcon.2⟩
      have := (V.toSubgroup ⊔ NN m).mul_mem hcon.1 (le_sup_right (a := V.toSubgroup) (hy'N i))
      simpa using this
    let b : α := ⟨(NN m ⊓ U', y'), (hNcl m).inter hUc, inf_le_left.trans (hNker m),
      fun i => by
        have h := hNker m (hy'N i)
        rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h
        rw [← h, hY], hconv'⟩
    have hmb : r m b := ⟨inf_le_left, hy'N⟩
    exact (hm b hmb).1.trans inf_le_right
  refine ⟨Y m, hY m, ?_⟩
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨O, hOs, hO, h1O⟩ := mem_nhds_iff.mp hs
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  rw [Filter.mem_cofinite]
  exact (hconv m V.toSubgroup V.isOpen (hle V)).subset fun i hi hiV => hi (hOs (hV hiV))

end Langlands.ProP
