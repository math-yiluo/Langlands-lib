import Langlands.Endoscopy.Tempered.ConicSeparationStatement

/-! # Conic separation by compactness and projected annihilators -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped _root_.Topology
open Filter HarmonicAnalysis HarmonicAnalysis.UnitConjugation

universe g u
namespace ConicSeparation

variable {F : Type} [Field F] [TopologicalSpace F]
    {Y : Type} [AddCommGroup Y] [Module F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y]
    {Z : Type u} [TopologicalSpace Z] [T2Space Z]

private theorem separate {χ : Y → Z} (hχ : Continuous χ)
    {C D : Set Y} (hc : IsCompact C) (hd : IsCompact D)
    (hdis : Disjoint C (χ ⁻¹' {χ 0})) {M : AddSubgroup Y} (hm : IsCompact (M : Set Y)) :
    ∃ U ∈ 𝓝 (0 : F × F), ∀ q ∈ U, ∀ c ∈ C, ∀ y ∈ M, ∀ w ∈ D,
      χ (c - q.1 • y) ≠ χ (q.2 • w) := by
  have := IsModuleTopology.isTopologicalAddGroup F Y
  let A := {r : (F × F) × Y × Y × Y |
    χ (r.2.1 - r.1.1 • r.2.2.1) ≠ χ (r.1.2 • r.2.2.2)}
  have ha : IsOpen A := isOpen_ne_fun
    (hχ.comp (continuous_snd.fst.sub (continuous_fst.fst.smul continuous_snd.snd.fst)))
    (hχ.comp (continuous_fst.snd.smul continuous_snd.snd.snd))
  have hs : ({0} : Set (F × F)) ×ˢ (C ×ˢ ((M : Set Y) ×ˢ D)) ⊆ A := by
    rintro ⟨q, c, y, w⟩ ⟨hq, hC, -⟩
    change q = 0 at hq
    subst q
    change χ (c - (0 : F) • y) ≠ χ ((0 : F) • w)
    rw [zero_smul, zero_smul, sub_zero]
    exact fun he => Set.disjoint_left.mp hdis hC he
  obtain ⟨U, _, hu, -, hu0, hb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton (hc.prod (hm.prod hd)) ha hs
  exact ⟨U, hu.mem_nhds (hu0 rfl), fun q hq c hC y hy w hw =>
    hab (a := (q, c, y, w)) ⟨hq, hb ⟨hC, hy, hw⟩⟩⟩

private theorem stable {p : Fˣ} (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    {L : AddSubgroup Y} (ho : IsOpen (L : Set Y)) (hc : IsCompact (L : Set Y)) :
    ∃ J : ℕ, ∀ m ≥ J, ∀ z ∈ L, p ^ m • z ∈ L := by
  have hs : ({0} : Set F) ×ˢ (L : Set Y) ⊆ (fun r : F × Y => r.1 • r.2) ⁻¹' (L : Set Y) := by
    rintro ⟨t, z⟩ ⟨ht, -⟩
    change t = 0 at ht
    change t • z ∈ L
    rw [ht, zero_smul]
    exact L.zero_mem
  obtain ⟨_, _, ha, -, ha0, hb, hab⟩ :=
    generalized_tube_lemma isCompact_singleton hc (ho.preimage continuous_smul) hs
  apply eventually_atTop.mp
  filter_upwards [hp.eventually (ha.mem_nhds (ha0 rfl))] with m hm z hz
  rw [Units.smul_def, Units.val_pow_eq_pow_val]
  exact hab (a := ((p : F) ^ m, z)) ⟨hm, hb hz⟩

private theorem normalize [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {χ : Y → Z} (hχ : Continuous χ) {p : Fˣ}
    (hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0))
    {C D : Set Y} (hc : IsCompact C) (hd : IsCompact D)
    (hdis : Disjoint C (χ ⁻¹' {χ 0})) {M L : AddSubgroup Y} (hm : IsCompact (M : Set Y))
    (hlo : IsOpen (L : Set Y)) (hlc : IsCompact (L : Set Y)) :
    ∃ K : Set Y, IsCompact K ∧ ∃ V ∈ 𝓝 (0 : F),
      ∀ (h : ℕ) (x : Y), (∀ y ∈ M, p ^ h • (x + y) ∈ C) →
      ∃ m : ℕ, p ^ m • x ∈ K ∧ (∀ z ∈ L, p ^ m • z ∈ L) ∧
        ∃ k : ℕ, ∀ s ∈ V, ∀ y ∈ M, ∀ w ∈ D,
          χ (p ^ k • (p ^ m • x - y)) ≠ χ (p ^ k • (s • w)) := by
  obtain ⟨U, hu, hsep⟩ := separate (F := F) hχ hc hd hdis hm
  obtain ⟨J, hj⟩ := stable hp hlo hlc
  have hlim : Tendsto (fun i : ℕ => ((p : F) ^ i, (0 : F))) atTop (𝓝 (0 : F × F)) :=
    hp.prodMk_nhds tendsto_const_nhds
  obtain ⟨A, hAU, ha, h0⟩ := mem_nhds_iff.mp hu
  obtain ⟨H, hh⟩ := (hlim.eventually (ha.mem_nhds h0)).exists
  let I := Set.Iic (H + J)
  have hI : I.Finite := Set.finite_Iic _
  let K := ⋃ k ∈ I, (fun c : Y => (p ^ k)⁻¹ • c) '' C
  have hK : IsCompact K :=
    hI.isCompact_biUnion fun k _ => hc.image (continuous_const_smul _)
  let V := {s : F | ∀ k ∈ I, ((0 : F), (p : F) ^ k * s) ∈ U ∧
      ((p : F) ^ H, (p : F) ^ k * s) ∈ U}
  have hv : V ∈ 𝓝 (0 : F) := by
    apply (eventually_all_finite hI).2
    intro k _
    have ht : Tendsto (fun s : F => (p : F) ^ k * s) (𝓝 0) (𝓝 0) := by
      have ht' : Continuous (fun s : F => (p : F) ^ k * s) :=
        continuous_const.mul continuous_id
      simpa only [mul_zero] using ht'.tendsto 0
    exact ((tendsto_const_nhds.prodMk_nhds ht).eventually hu).and
      ((tendsto_const_nhds.prodMk_nhds ht).eventually (mem_of_superset (ha.mem_nhds hh) hAU))
  refine ⟨K, hK, V, hv, ?_⟩
  intro h x hx
  have hx0 : p ^ h • x ∈ C := by simpa using hx 0 M.zero_mem
  obtain ⟨m, k, hk, hkm, hstable, hor⟩ :
      ∃ m k : ℕ, k ∈ I ∧ k + m = h ∧ (∀ z ∈ L, p ^ m • z ∈ L) ∧
        (m = 0 ∨ k = H) := by
    by_cases hsmall : h ≤ H + J
    · exact ⟨0, h, hsmall, rfl, fun z hz => by simpa using hz, Or.inl rfl⟩
    exact ⟨h - H, H, Nat.le_add_right _ _, by omega, hj _ (by omega), Or.inr rfl⟩
  refine ⟨m, ?_, hstable, k, ?_⟩
  · refine Set.mem_biUnion hk ⟨_, hx0, ?_⟩
    rw [← hkm, pow_add, mul_smul]
    exact inv_smul_smul _ _
  intro s hs y hy w hw
  rw [smul_sub, ← mul_smul, ← pow_add, hkm, Units.smul_def (p ^ k) (s • w),
    Units.val_pow_eq_pow_val, ← mul_smul]
  rcases hor with rfl | rfl
  · change k = h at hkm
    subst h
    have hc' := hx (-y) (M.neg_mem hy)
    rw [← sub_eq_add_neg, smul_sub] at hc'
    simpa only [zero_smul, sub_zero] using
      hsep _ (hs k hk).1 _ hc' y hy w hw
  · rw [Units.smul_def (p ^ k) y, Units.val_pow_eq_pow_val]
    exact hsep _ (hs k hk).2 _ hx0 y hy w hw

end ConicSeparation

/-- Shrink the dilation just enough to separate the normalized frequency from
every conjugate projected dual sum. Apply compact open duality to find the phase. -/
theorem conicSeparation : ConicSeparationStatement.{g,u} := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ Z _ _ χ p
    hχ hχg hβ hp C hc hdis M W hmo hmc hwo hwc
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  let hB := isSelfDualBicharacter_pairingCharacter ψ hs hn
  let D := hB.annihilator (W : Set Y)
  let L := hB.annihilator (M : Set Y)
  have hd : IsCompact (D : Set Y) := hB.isCompact_annihilator_compactOpen W hwo hwc
  have hlo : IsOpen (L : Set Y) := hB.isOpen_annihilator hmc
  have hlc : IsCompact (L : Set Y) := hB.isCompact_annihilator_compactOpen M hmo hmc
  obtain ⟨K, hk, V, hv, hnorm⟩ := ConicSeparation.normalize hχ hp hc hd hdis hmc hlo hlc
  refine ⟨K, hk, V, hv, ?_⟩
  intro h x hx
  obtain ⟨m, hK, hL, k, hsep⟩ := hnorm h x hx
  refine ⟨m, hK, hL, ?_⟩
  intro s hsV g
  let i : Y →+ Y := {
    toFun z := g⁻¹ • (s • z)
    map_zero' := by simp
    map_add' := by simp [smul_add] }
  let adj : Y →+ Y := {
    toFun w := g • (s • w)
    map_zero' := by simp
    map_add' := by simp [smul_add] }
  have hadj : Continuous adj := (continuous_const_smul s).const_smul g
  have hcompat : ∀ w z, pairingCharacter ψ β (adj w) z = pairingCharacter ψ β w (i z) := by
    intro w z
    change ψ.complex (β (g • (s • w)) z) = ψ.complex (β w (g⁻¹ • (s • z)))
    rw [← hβ g w (g⁻¹ • (s • z)), smul_inv_smul,
      smul_comm g s, map_smul β, LinearMap.smul_apply, map_smul (β (g • w))]
  by_contra! hall
  have hmem : p ^ m • x ∈ hB.annihilator ((W.comap i ⊓ L : AddSubgroup Y) : Set Y) := by
    intro z hz
    exact hall z hz.2 hz.1
  rw [projectedAnnihilator hB hB dY.measure dY.measure i adj W L hadj hcompat hwo hwc hlo hlc,
    show hB.annihilator (L : Set Y) = M from
      compactOpenDoubleAnnihilator hB M dY.measure hmo hmc] at hmem
  obtain ⟨a, ha, y, hy, he⟩ := AddSubgroup.mem_sup.mp hmem
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp ha
  apply hsep s hsV y hy w hw
  rw [← he, add_sub_cancel_right]
  change χ (p ^ k • (g • (s • w))) = χ (p ^ k • (s • w))
  rw [Units.smul_def, ← smul_comm g (↑(p ^ k) : F), hχg, Units.smul_def]

end Langlands.Endoscopy.Tempered
