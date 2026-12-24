import Langlands.Covering.KaplanSzpruch.LocalSplittings
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates

/-! # Uniform conjugation on sufficiently small subgroups -/

noncomputable section

open Set Filter Topology
open scoped Pointwise
open Langlands.BruhatTits.SpecialCompact

namespace Langlands.Covering.KaplanSzpruch

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  {π : E →* G} {H : Subgroup G} {s : H →* E}

private theorem IsLift.eq_of_mem_range (hs : IsLift π H s) {x : H} {z : E}
    (hz : z ∈ s.range) (hx : x.val = π z) : s x = z := by
  obtain ⟨y, rfl⟩ := hz
  exact congrArg s (Subtype.ext (hx.trans (hs.2 y)))

private theorem IsLift.range_nhds (hs : IsLift π H s) (hπ : LocalCoverProperties π)
    (ho : IsOpen (H : Set G)) : (s.range : Set E) ∈ 𝓝 1 := by
  have hop : IsOpen (s.range : Set E) := ((hπ.2.2.2.2.1 H s hs).2 ho).isOpen_range
  exact hop.mem_nhds s.range.one_mem

theorem IsLift.small_agreement (hs : IsLift π H s) (hπ : LocalCoverProperties π)
    (ho : IsOpen (H : Set G)) {U : Subgroup G} {t : U →* E} (ht : IsLift π U t) :
    ∃ V ∈ 𝓝 (1 : G), ∀ (x : H) (y : U), x.val ∈ V → x.val = y.val → s x = t y := by
  have hmem : t ⁻¹' (s.range : Set E) ∈ 𝓝 1 := ht.1.continuousAt
    (by rw [map_one]; exact hs.range_nhds hπ ho)
  obtain ⟨V, hV, h⟩ := (mem_nhds_subtype _ _ _).mp hmem
  refine ⟨V, hV, fun x y hx he => hs.eq_of_mem_range (h (a := y) ?_) (he.trans (ht.2 y).symm)⟩
  exact show y.val ∈ V from he ▸ hx

variable [IsTopologicalGroup E]

/-- Properness permits a uniform choice for every lift of every element of a compact set. -/
private theorem compact_control (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {C : Set G} (hc : IsCompact C) {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (x : H), x.val ∈ W → ∀ a : E, π a ∈ C →
      ∃ y : H, y.val ∈ V ∧ y.val = π a * x.val * (π a)⁻¹ ∧ s y = a * s x * a⁻¹ := by
  have htarget : s '' {y : H | y.val ∈ V} ∈ 𝓝 (1 : E) := by
    rw [← map_one s]
    exact ((hπ.2.2.2.2.1 H s hs).2 ho).isOpenMap.image_mem_nhds
      (continuous_subtype_val.continuousAt hV)
  have hsmall : ∀ᶠ x in 𝓝 (1 : H), ∀ a ∈ π ⁻¹' C,
      a * s x * a⁻¹ ∈ s '' {y : H | y.val ∈ V} := by
    apply (hπ.2.2.1.isCompact_preimage hc).eventually_forall_of_forall_eventually
    intro a _
    have hcont : Continuous (fun p : H × E => p.2 * s p.1 * p.2⁻¹) :=
      (continuous_snd.mul (hs.1.comp continuous_fst)).mul continuous_snd.inv
    exact (hcont.tendsto (1, a)).eventually_mem (by simpa using htarget)
  obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).mp hsmall
  refine ⟨W, hW, fun x hx a ha => ?_⟩
  obtain ⟨y, hy, he⟩ := h (a := x) hx a ha
  refine ⟨y, hy, ?_, he⟩
  rw [← hs.2 y, he, map_mul, map_mul, map_inv, hs.2]

/-- On the Levi factor, checking finitely many generators suffices. -/
private theorem lifted_commutation (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {T M : Subgroup G} (hf : T.FG)
    (hc : ∀ t ∈ T, ∀ m ∈ M, Commute t m) :
    ∃ W ∈ 𝓝 (1 : G), ∀ (x : H), x.val ∈ W → x.val ∈ M →
      ∀ a : E, π a ∈ T → s x = a * s x * a⁻¹ := by
  obtain ⟨A, hA, hfin⟩ := (Subgroup.fg_iff T).mp hf
  obtain ⟨W, hW, h⟩ := compact_control hπ ho hs hfin.isCompact univ_mem
  refine ⟨W, hW, fun x hx hm => ?_⟩
  let Z := Subgroup.centralizer ({s x} : Set E)
  have hz : π.ker ≤ Z := hπ.1.ker_le_center.trans (Subgroup.center_le_centralizer _)
  have ht : T ≤ Z.map π := by
    rw [← hA, Subgroup.closure_le]
    intro t ht
    obtain ⟨a, rfl⟩ := hπ.1.surjective t
    obtain ⟨y, _, hy, hsy⟩ := h x hx a ht
    have ht' : π a ∈ T := hA ▸ Subgroup.subset_closure ht
    rw [(hc _ ht' _ hm).eq, mul_inv_cancel_right] at hy
    rw [show y = x from Subtype.ext hy] at hsy
    refine ⟨a, Subgroup.mem_centralizer_iff.mpr ?_, rfl⟩
    rintro _ rfl
    exact (eq_mul_inv_iff_mul_eq.mp hsy)
  intro a ha
  have ha' : a ∈ Z := by
    rw [← Subgroup.comap_map_eq_self hz]
    exact ht ha
  exact eq_mul_inv_iff_mul_eq.mpr ((Subgroup.mem_centralizer_iff.mp ha') _ rfl)

omit [TopologicalSpace G] in
private theorem factor_in_domain {K M U W : Subgroup G} (hK : K ≤ H)
    (hd : HasIwahoriIntersectionDecomposition K M U W) (x : H) (hx : x.val ∈ K) :
    ∃ u m v : H, u.val ∈ K ∧ u.val ∈ W ∧ m.val ∈ K ∧ m.val ∈ M ∧
      v.val ∈ K ∧ v.val ∈ U ∧ x = u * m * v := by
  obtain ⟨⟨u, m, v⟩, he⟩ := hd.2 ⟨_, hx⟩
  exact ⟨⟨u, hK u.property.1⟩, ⟨m, hK m.property.1⟩, ⟨v, hK v.property.1⟩,
    u.property.1, u.property.2, m.property.1, m.property.2, v.property.1, v.property.2,
    Subtype.ext (congrArg (fun z : K => z.val) he.symm)⟩

omit [IsTopologicalGroup E] in
private theorem lattice_control {K P U Q W M T : Subgroup G} {t : U →* E} {r : W →* E}
    (hK : K ≤ H) (hP : T ≤ P) (hQ : T ≤ Q) (hc : ∀ a ∈ T, ∀ m ∈ M, Commute a m)
    (ht : IsEquivariantLift π P U t) (hr : IsEquivariantLift π Q W r)
    (hU : ∀ (x : H) (y : U), x.val ∈ K → x.val = y.val → s x = t y)
    (hW : ∀ (x : H) (y : W), x.val ∈ K → x.val = y.val → s x = r y)
    (hM : ∀ x : H, x.val ∈ K → x.val ∈ M → ∀ a : E, π a ∈ T → s x = a * s x * a⁻¹)
    (hinj : Function.Injective (fun x : W × M × U => x.1.val * x.2.1.val * x.2.2.val))
    (hd : HasIwahoriIntersectionDecomposition K M U W) :
    ∀ a : E, π a ∈ T → ∀ x y : H, x.val ∈ K → y.val ∈ K →
      y.val = π a * x.val * (π a)⁻¹ → s y = a * s x * a⁻¹ := by
  intro a ha x y hx hy he
  obtain ⟨u, m, v, hu, hu', hm, hm', hv, hv', rfl⟩ := factor_in_domain hK hd x hx
  obtain ⟨b, n, c, hb, hb', hn, hn', hcK, hc', rfl⟩ := factor_in_domain hK hd y hy
  obtain ⟨u', eu, eul⟩ := hr.2 a (hQ ha) ⟨u.val, hu'⟩
  obtain ⟨v', ev, evl⟩ := ht.2 a (hP ha) ⟨v.val, hv'⟩
  have hmid : π a * m.val * (π a)⁻¹ = m.val := by
    rw [(hc _ ha _ hm').eq, mul_inv_cancel_right]
  have hf : ((⟨b.val, hb'⟩, ⟨n.val, hn'⟩, ⟨c.val, hc'⟩) : W × M × U) =
      (u', ⟨m.val, hm'⟩, v') := by
    apply hinj
    change b.val * n.val * c.val = u'.val * m.val * v'.val
    simp only [Subgroup.coe_mul] at he
    rw [he, eu, ev]
    simp only [← conj_mul, hmid]
  have eb := congrArg (fun z : W × M × U => z.1.val) hf
  have en : n = m := Subtype.ext (congrArg (fun z : W × M × U => z.2.1.val) hf)
  have ec := congrArg (fun z : W × M × U => z.2.2.val) hf
  have em := hM m hm hm' a ha
  rw [map_mul, map_mul, map_mul, map_mul, hW b u' hb eb, hU c v' hcK ec, en, eul, evl,
    ← hW u _ hu rfl, ← hU v _ hv rfl]
  simp only [← conj_mul, ← em]

private theorem exists_lattice_control (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {P U Q W M T : Subgroup G} {t : U →* E} {r : W →* E}
    (hP : T ≤ P) (hQ : T ≤ Q) (hf : T.FG) (hc : ∀ a ∈ T, ∀ m ∈ M, Commute a m)
    (ht : IsEquivariantLift π P U t) (hr : IsEquivariantLift π Q W r)
    (hinj : Function.Injective (fun x : W × M × U => x.1.val * x.2.1.val * x.2.2.val))
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧
      HasIwahoriIntersectionDecomposition K M U W) :
    ∃ K : Subgroup G, K ≤ H ∧ IsOpen (K : Set G) ∧
      ∀ a : E, π a ∈ T → ∀ x y : H, x.val ∈ K → y.val ∈ K →
        y.val = π a * x.val * (π a)⁻¹ → s y = a * s x * a⁻¹ := by
  obtain ⟨A, hA, hu⟩ := hs.small_agreement hπ ho ht.1
  obtain ⟨B, hB, hw⟩ := hs.small_agreement hπ ho hr.1
  obtain ⟨D, hD, hm⟩ := lifted_commutation hπ ho hs hf hc
  obtain ⟨K, hKo, _, hK, hd⟩ := hb _
    (inter_mem (ho.mem_nhds H.one_mem) (inter_mem hA (inter_mem hB hD)))
  have hkh : K ≤ H := fun _ hx => (hK hx).1
  exact ⟨K, hkh, hKo, lattice_control hkh hP hQ hc ht hr
    (fun x y hx => hu x y (hK hx).2.1) (fun x y hx => hw x y (hK hx).2.2.1)
    (fun x hx => hm x (hK hx).2.2.2) hinj hd⟩

omit [IsTopologicalGroup E] in
theorem IsLift.compatibleOn_of_conjugation (hs : IsLift π H s) {D : Subgroup G} (hd : D ≤ H)
    (h : ∀ (a : E) (x y : H), x.val ∈ D → y.val ∈ D → y.val = π a * x.val * (π a)⁻¹ →
      s y = a * s x * a⁻¹) : CompatibleOn π H s D := by
  intro a
  refine ⟨h a, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, he⟩, y, hy, rfl⟩
    refine ⟨y, ⟨⟨x, hx, ?_⟩, hy⟩, rfl⟩
    change a * s x * a⁻¹ = s y at he
    simpa only [MulAut.conj_apply, map_mul, map_inv, hs.2] using congrArg π he
  · rintro _ ⟨y, ⟨⟨x, hx, he⟩, hy⟩, rfl⟩
    let z : H := ⟨x, hd hx⟩
    exact ⟨⟨s z, ⟨z, hx, rfl⟩, (h a z y hx hy he.symm).symm⟩, y, hy, rfl⟩

variable [IsTopologicalGroup G]

/-- Shrink once more to absorb both compact factors of a Cartan decomposition. -/
private theorem absorb_compact (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {K T : Subgroup G} (hK : K ≤ H) (hKo : IsOpen (K : Set G))
    (hl : ∀ a : E, π a ∈ T → ∀ x y : H, x.val ∈ K → y.val ∈ K →
      y.val = π a * x.val * (π a)⁻¹ → s y = a * s x * a⁻¹)
    {C : Set G} (hC : IsCompact C) (hprod : ∀ g : G, ∃ a ∈ C, ∃ t ∈ T, ∃ b ∈ C, g = a * t * b) :
    ∃ B : Subgroup G, B ≤ H ∧ IsOpen (B : Set G) ∧ IsCompact (B : Set G) ∧
      ∀ D ≤ B, CompatibleOn π H s D := by
  have hk := hKo.mem_nhds K.one_mem
  obtain ⟨V, hV, h⟩ := compact_control hπ ho hs (hC.union hC.inv) hk
  obtain ⟨B, hBo, hBc, hsub, _⟩ := hπ.2.2.2.2.2 _ (inter_mem hk hV)
  have hBH : B ≤ H := fun _ hb => hK (hsub hb).1
  refine ⟨B, hBH, hBo, hBc, fun D hD => hs.compatibleOn_of_conjugation (hD.trans hBH) ?_⟩
  intro a x y hx hy he
  obtain ⟨u, hu, t, ht, v, hv, hprod'⟩ := hprod (π a)
  obtain ⟨l, rfl⟩ := hπ.1.surjective u
  obtain ⟨b, rfl⟩ := hπ.1.surjective v
  obtain ⟨x', hx', ex, esx⟩ := h x (hsub (hD hx)).2 b (Or.inl hv)
  obtain ⟨y', hy', ey, esy⟩ := h y (hsub (hD hy)).2 l⁻¹
    (Or.inr (by rw [map_inv, Set.mem_inv, inv_inv]; exact hu))
  let e := l⁻¹ * a * b⁻¹
  have heT : π e ∈ T := by
    simp only [e, map_mul, map_inv, hprod', mul_assoc, mul_inv_cancel, mul_one,
      inv_mul_cancel_left, ht]
  have hxy : y'.val = π e * x'.val * (π e)⁻¹ := by
    rw [ey, ex, he]
    simp only [e, map_mul, map_inv]
    group
  have hmid := hl e heT x' y' hx' hy' hxy
  apply (MulAut.conj l⁻¹).injective
  rw [MulAut.conj_apply, ← esy, hmid, esx, MulAut.conj_apply]
  dsimp [e]
  group

theorem uniform_compatible (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {P U Q W M T : Subgroup G} {t : U →* E} {r : W →* E}
    (hP : T ≤ P) (hQ : T ≤ Q) (hf : T.FG) (hc : ∀ a ∈ T, ∀ m ∈ M, Commute a m)
    (ht : IsEquivariantLift π P U t) (hr : IsEquivariantLift π Q W r)
    {C : Set G} (hC : IsCompact C) (hprod : ∀ g : G, ∃ a ∈ C, ∃ t ∈ T, ∃ b ∈ C, g = a * t * b)
    (hinj : Function.Injective (fun x : W × M × U => x.1.val * x.2.1.val * x.2.2.val))
    (hb : ∀ V ∈ 𝓝 (1 : G), ∃ K : Subgroup G,
      IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ V ∧
      HasIwahoriIntersectionDecomposition K M U W) :
    ∃ B : Subgroup G, B ≤ H ∧ IsOpen (B : Set G) ∧ IsCompact (B : Set G) ∧
      ∀ D ≤ B, CompatibleOn π H s D := by
  obtain ⟨K, hK, hoK, hl⟩ := exists_lattice_control hπ ho hs hP hQ hf hc ht hr hinj hb
  exact absorb_compact hπ ho hs hK hoK hl hC hprod

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- Once conjugation is uniform, contraction propagates agreement from a neighborhood
of the identity to the entire intersection with the radical. -/
theorem agreement_of_contraction (hπ : LocalCoverProperties π) (ho : IsOpen (H : Set G))
    (hs : IsLift π H s) {B : Subgroup G} (hB : B ≤ H) (hBo : IsOpen (B : Set G))
    (hc : CompatibleOn π H s B) {P U : Subgroup G} {t : U →* E}
    (ht : IsEquivariantLift π P U t) {g : G} (hg : g ∈ P)
    (hlim : ∀ u : U, Tendsto (fun p : ℕ × U => g ^ p.1 * p.2.val * (g ^ p.1)⁻¹)
      (atTop ×ˢ 𝓝 u) (𝓝 1)) (x : H) (y : U) (hx : x.val ∈ B) (he : x.val = y.val) :
    s x = t y := by
  obtain ⟨V, hV, hagree⟩ := hs.small_agreement hπ ho ht.1
  have hconst : Tendsto (fun n : ℕ => (n, y)) atTop (atTop ×ˢ 𝓝 y) :=
    tendsto_id.prodMk tendsto_const_nhds
  obtain ⟨n, hn, hv⟩ := ((hlim y).comp hconst).eventually_mem
    (inter_mem (hBo.mem_nhds B.one_mem) hV) |>.exists
  obtain ⟨a, ha⟩ := hπ.1.surjective (g ^ n)
  obtain ⟨z, hz, htz⟩ := ht.2 a (ha ▸ P.pow_mem hg n) y
  rw [ha] at hz
  have hzB : z.val ∈ B := hz.symm ▸ (show g ^ n * y.val * (g ^ n)⁻¹ ∈ B from hn)
  have hzV : z.val ∈ V := hz.symm ▸ (show g ^ n * y.val * (g ^ n)⁻¹ ∈ V from hv)
  let w : H := ⟨z.val, hB hzB⟩
  have hsw := (hc a).1 x w hx hzB (by rw [ha, he]; exact hz)
  apply (MulAut.conj a).injective
  rw [MulAut.conj_apply, MulAut.conj_apply, ← hsw, ← htz]
  exact hagree w z hzV rfl

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- A fixed level admits equivariance by its full normalizer. -/
theorem CompatibleOn.normalizer {D : Subgroup G} (hc : CompatibleOn π H s D)
    (hs : IsLift π H s) (hd : D ≤ H) :
    IsEquivariantLift π (Subgroup.normalizer D) D (s.comp (Subgroup.inclusion hd)) := by
  have hi : Continuous (Subgroup.inclusion hd) :=
    continuous_subtype_val.subtype_mk (fun x : D => hd x.property)
  refine ⟨⟨hs.1.comp hi, fun x => hs.2 _⟩, fun a ha x => ?_⟩
  have hy := (Subgroup.mem_normalizer_iff.mp ha x.val).mp x.property
  exact ⟨⟨_, hy⟩, rfl, (hc a).1 _ _ x.property hy rfl⟩

omit [IsTopologicalGroup E] [IsTopologicalGroup G] in
/-- The indexed form for levels eventually contained in every identity neighborhood.
It applies also to the intersection with any subgroup, with its own normalizer. -/
theorem IsLift.eventually_compatible (hs : IsLift π H s) {B : Subgroup G}
    (hB : B ≤ H) (ho : IsOpen (B : Set G)) (hc : ∀ D ≤ B, CompatibleOn π H s D)
    (Γ : ℕ → Subgroup G) (hΓ : ∀ V ∈ 𝓝 (1 : G), ∀ᶠ i in atTop, (Γ i : Set G) ⊆ V) :
    ∀ᶠ i in atTop, ∃ h : Γ i ≤ H, CompatibleOn π H s (Γ i) ∧
      ∀ (A : Subgroup G) (hA : A ≤ Γ i),
        IsEquivariantLift π (Subgroup.normalizer A) A (s.comp (Subgroup.inclusion (hA.trans h))) := by
  filter_upwards [hΓ _ (ho.mem_nhds B.one_mem)] with i hi
  have hl : Γ i ≤ B := hi
  exact ⟨hl.trans hB, hc _ hl, fun A hA =>
    (hc A (hA.trans hl)).normalizer hs (hA.trans (hl.trans hB))⟩

end Langlands.Covering.KaplanSzpruch
