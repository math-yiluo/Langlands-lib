import Langlands.Endoscopy.Weighted.RadicalBound
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Proof of the compact bounds for twisted conjugation along a contracting radical -/

noncomputable section
open Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w s

namespace RadicalBound

variable {G : Type u} [Group G] {X : Type v}

/-- Right conjugation of a point is left translation by its displacement
`n⁻¹ ad(δ)(n)`. -/
theorem conj_eq_left_displacement (B : TwistedSpace G X) (δ : X) (n : G) :
    B.conj n δ = B.left (n⁻¹ * B.ad δ n) δ := by
  rw [TwistedSpace.conj, B.commute, B.mul_left, ← B.right_eq_left_ad]

/-- An element stabilizes `δ` exactly when its displacement is trivial. -/
theorem mem_centralizer_iff_displacement (B : TwistedSpace G X) (δ : X) (n : G) :
    n ∈ B.centralizer δ ↔ n⁻¹ * B.ad δ n = 1 := by
  rw [B.mem_centralizer_iff_ad_eq, inv_mul_eq_one, eq_comm]

/-- The displacement commutes with conjugation by powers of an element
of the stabilizer. -/
theorem displacement_conj_pow (B : TwistedSpace G X) (δ : X) {t : G}
    (ht : t ∈ B.centralizer δ) (r : ℕ) (n : G) :
    (t ^ r * n * (t ^ r)⁻¹)⁻¹ * B.ad δ (t ^ r * n * (t ^ r)⁻¹) =
      t ^ r * (n⁻¹ * B.ad δ n) * (t ^ r)⁻¹ := by
  have had : B.ad δ t = t := (B.mem_centralizer_iff_ad_eq δ t).mp ht
  simp only [map_mul, map_inv, map_pow, had]
  group

/-- Conjugation by powers of an element normalizing `N` preserves `N`. -/
theorem conj_pow_mem {N : Subgroup G} {t : G} (h : ∀ n ∈ N, t * n * t⁻¹ ∈ N) (r : ℕ)
    {n : G} (hn : n ∈ N) : t ^ r * n * (t ^ r)⁻¹ ∈ N := by
  induction r with
  | zero => simpa using hn
  | succ r ih =>
    have := h _ ih
    rw [pow_succ', mul_inv_rev]
    simpa only [mul_assoc] using this

end RadicalBound

open RadicalBound

/-- The displacement bound: near the class `c`, a compact bound on the
displacement `n⁻¹ ad(ι y)(n)` over a compact set of Levi points bounds
the radical coordinate `n`. -/
theorem displacementBound : DisplacementBoundStatement.{u,v,w,s} := by
  intro G _ _ _ _ _ X _ _ Y _ C _ _ B ι N t π c hB hR hπ hiso L T hL hT
  have hΦ := hR.chart
  -- The Levi embedding is continuous.
  have hι : Continuous ι := by
    have := hΦ.continuous.comp
      (continuous_id.prodMk (continuous_const : Continuous fun _ : Y => (1 : N)))
    simpa [Function.comp_def, B.one_left] using this
  -- The displacement as a continuous map `Y × N → N`.
  let d : Y × N → N := fun p =>
    ⟨p.2.val⁻¹ * B.ad (ι p.1) p.2.val, N.mul_mem (N.inv_mem p.2.2) (hR.stable p.1 _ p.2.2)⟩
  have hd : Continuous d := by
    have h1 : Continuous fun p : Y × N => (p.1, d p) := by
      rw [hΦ.toIsEmbedding.continuous_iff]
      have h2 : ((fun p : Y × N => B.left p.2.val (ι p.1)) ∘ fun p : Y × N => (p.1, d p)) =
          fun p : Y × N => B.right (B.left (p.2.val)⁻¹ (ι p.1)) p.2.val := by
        funext p
        exact (conj_eq_left_displacement B (ι p.1) p.2.val).symm
      rw [h2]
      have hv : Continuous fun p : Y × N => p.2.val := continuous_subtype_val.comp continuous_snd
      exact hB.continuous_right.comp
        ((hB.continuous_left.comp (hv.inv.prodMk (hι.comp continuous_fst))).prodMk hv)
    exact continuous_snd.comp h1
  -- A compact neighbourhood of the identity.
  obtain ⟨W, hW, hW1⟩ := exists_compact_mem_nhds (1 : G)
  have hW1i : (1 : G) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW1
  have hconjc : Continuous fun m : G => t⁻¹ * m * t :=
    (continuous_const.mul continuous_id).mul continuous_const
  -- The compact annulus of first entries into `W`.
  let K : Set G := W ∩ ((N : Set G) ∩ (fun m => t⁻¹ * m * t) ⁻¹' (interior W)ᶜ)
  have hK : IsCompact K :=
    hW.inter_right (hR.closed.inter (isOpen_interior.isClosed_compl.preimage hconjc))
  let KN : Set N := Subtype.val ⁻¹' K
  have hKN : IsCompact KN := hR.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  let S : Set (Y × N) := L ×ˢ KN
  have hS : IsCompact S := hL.prod hKN
  let f : Y × N → C × G := fun p => (π p.1, (d p).val)
  have hf : Continuous f :=
    (hπ.comp continuous_fst).prodMk (continuous_subtype_val.comp hd)
  have hclosed : IsClosed (f '' S) := (hS.image hf).isClosed
  -- The image of the annulus misses `(c, 1)`, by contraction and isolation.
  have hnot : (c, (1 : G)) ∉ f '' S := by
    rintro ⟨⟨y, m⟩, ⟨-, hm⟩, hfm⟩
    simp only [f, Prod.mk.injEq] at hfm
    obtain ⟨hyc, hdm⟩ := hfm
    have hmZ : m.val ∈ B.centralizer (ι y) :=
      (mem_centralizer_iff_displacement B _ _).mpr hdm
    have hev := hiso y hyc
    obtain ⟨r, hr⟩ := (hR.contracts {m.val} isCompact_singleton
      (Set.singleton_subset_iff.mpr m.2)
      {n | n ∈ N → n ∈ B.centralizer (ι y) → n = 1} hev).exists
    have h1 : t ^ r * m.val * (t ^ r)⁻¹ ∈ N → t ^ r * m.val * (t ^ r)⁻¹ ∈ B.centralizer (ι y) →
        t ^ r * m.val * (t ^ r)⁻¹ = 1 := hr m.val (Set.mem_singleton _)
    have htr : t ^ r ∈ B.centralizer (ι y) := Subgroup.pow_mem _ (hR.fixed y) r
    have hm1 := h1 (conj_pow_mem hR.normalizes r m.2)
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ htr hmZ) (Subgroup.inv_mem _ htr))
    have hmone : m.val = 1 := by
      have := congrArg (fun g => (t ^ r)⁻¹ * g * t ^ r) hm1
      simpa [mul_assoc] using this
    have hmK : m.val ∈ K := hm
    apply hmK.2.2
    simpa [hmone] using hW1i
  have hopen : (f '' S)ᶜ ∈ 𝓝 (c, (1 : G)) := hclosed.isOpen_compl.mem_nhds hnot
  obtain ⟨U₀, hU₀, V₀, hV₀, hUV⟩ := mem_nhds_prod_iff.mp hopen
  -- Uniform contraction of the compact set of displacements.
  obtain ⟨R, hRR⟩ := eventually_atTop.mp
    (hR.contracts (T ∩ N) (hT.inter_right hR.closed) Set.inter_subset_right V₀ hV₀)
  -- Finitely many conjugates of `W`.
  let A : Set G := ⋃ r ∈ Finset.range (R + 1), (fun g => (t ^ r)⁻¹ * g * t ^ r) '' W
  have hA : IsCompact A := (Finset.range (R + 1)).isCompact_biUnion fun r _ =>
    hW.image ((continuous_const.mul continuous_id).mul continuous_const)
  refine ⟨U₀, hU₀, A, hA, ?_⟩
  intro y hy hyU n hn hdn
  suffices h : ∃ r ≤ R, t ^ r * n * (t ^ r)⁻¹ ∈ W by
    obtain ⟨r, hrR, hrW⟩ := h
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hrR)) ⟨_, hrW, ?_⟩
    group
  by_contra hcon
  push Not at hcon
  classical
  have hex : ∃ r, t ^ r * n * (t ^ r)⁻¹ ∈ W :=
    (hR.contracts {n} isCompact_singleton (Set.singleton_subset_iff.mpr hn) W hW1).exists.imp
      fun r hr => hr n (Set.mem_singleton _)
  have hr₀W : t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹ ∈ W := Nat.find_spec hex
  have hr₀R : R < Nat.find hex := by
    by_contra h
    push Not at h
    exact hcon _ h hr₀W
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hkW : t ^ k * n * (t ^ k)⁻¹ ∉ W := Nat.find_min hex (by omega)
  have hmN : t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹ ∈ N := conj_pow_mem hR.normalizes _ hn
  have hstep : t⁻¹ * (t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹) * t =
      t ^ k * n * (t ^ k)⁻¹ := by
    rw [hk]
    group
  have hmK : t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹ ∈ K := by
    refine ⟨hr₀W, hmN, fun hint => hkW (interior_subset ?_)⟩
    have hint' : t⁻¹ * (t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹) * t ∈ interior W := hint
    rwa [hstep] at hint'
  have hdN : n⁻¹ * B.ad (ι y) n ∈ T ∩ N :=
    ⟨hdn, N.mul_mem (N.inv_mem hn) (hR.stable y n hn)⟩
  have hdV : (d (y, ⟨_, hmN⟩)).val ∈ V₀ := by
    change (t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹)⁻¹ *
      B.ad (ι y) (t ^ Nat.find hex * n * (t ^ Nat.find hex)⁻¹) ∈ V₀
    rw [displacement_conj_pow B (ι y) (hR.fixed y)]
    exact hRR _ hr₀R.le _ hdN
  exact (hUV (show f (y, ⟨_, hmN⟩) ∈ U₀ ×ˢ V₀ from ⟨hyU, hdV⟩))
    ⟨(y, ⟨_, hmN⟩), ⟨hy, hmK⟩, rfl⟩

/-- The conjugation bound: near the class `c`, a compact bound on the
twisted conjugate `n⁻¹ ι(y) n` bounds both `y` and `n`. -/
theorem conjugationBound : ConjugationBoundStatement.{u,v,w,s} := by
  intro G _ _ _ _ _ X _ _ Y _ C _ _ B ι N t π c hB hR hπ hiso T hT
  let P : Set (Y × N) := (fun p : Y × N => B.left p.2.val (ι p.1)) ⁻¹' T
  have hP : IsCompact P := hR.chart.isCompact_preimage hT
  have hL : IsCompact (Prod.fst '' P) := hP.image continuous_fst
  obtain ⟨U, hU, A, hA, hbound⟩ := displacementBound B ι N t π c hB hR hπ hiso
    (Prod.fst '' P) ((fun p : Y × N => p.2.val) '' P) hL
    (hP.image (continuous_subtype_val.comp continuous_snd))
  refine ⟨U, hU, Prod.fst '' P, A, hL, hA, ?_⟩
  intro y hyU n hn hconj
  have hmem : (y, (⟨n⁻¹ * B.ad (ι y) n, N.mul_mem (N.inv_mem hn) (hR.stable y n hn)⟩ : N)) ∈ P := by
    change B.left (n⁻¹ * B.ad (ι y) n) (ι y) ∈ T
    rwa [← conj_eq_left_displacement]
  exact ⟨⟨_, hmem, rfl⟩, hbound y ⟨_, hmem, rfl⟩ hyU n hn ⟨_, hmem, rfl⟩⟩

/-- Compact bounds for twisted conjugation along a contracting radical. -/
theorem radicalBound : RadicalBoundStatement.{u,v,w,s} :=
  ⟨displacementBound, conjugationBound⟩

end Langlands.Endoscopy.Weighted.Unramified
