import Langlands.Covering.KaplanSzpruch.LocalSplittings

/-! # Contracted lifts over contracted subgroups

For a lift `a` of an element `g` that contracts a subgroup `U` to the identity, every point
of `U` has exactly one lift whose conjugates by the powers of `a` tend to the identity. These
lifts form the unique equivariant lift of `U` under the normalization, joint contraction and
decomposition hypotheses below. This is the lifting result of Kaplan–Szpruch, §2, which cites
it from Mœglin–Waldspurger, Appendix I. The proof here, by contraction, differs from theirs. -/

noncomputable section

open Filter Topology Set

namespace Langlands.Covering.KaplanSzpruch

section Contracted

variable {G E : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  (π : E →* G)

/-- `y` lifts `x`, and its conjugates by the powers of `a` tend to the identity. -/
def IsContractedLift (a y : E) (x : G) : Prop :=
  π y = x ∧ Tendsto (fun n : ℕ => a ^ n * y * (a ^ n)⁻¹) atTop (𝓝 1)

variable {π}

omit [TopologicalSpace E] in
theorem conj_pow_mul (a y z : E) (n : ℕ) :
    a ^ n * (y * z) * (a ^ n)⁻¹ = (a ^ n * y * (a ^ n)⁻¹) * (a ^ n * z * (a ^ n)⁻¹) := by
  group

omit [TopologicalSpace E] in
/-- Conjugating by `m` commutes with conjugating by `a ^ n` when their commutator is central. -/
theorem conj_pow_conj_of_mem_center {a m : E} (y : E) (n : ℕ)
    (hm : a ^ n * m * (a ^ n)⁻¹ * m⁻¹ ∈ Subgroup.center E) :
    a ^ n * (m * y * m⁻¹) * (a ^ n)⁻¹ = m * (a ^ n * y * (a ^ n)⁻¹) * m⁻¹ := by
  obtain ⟨w, hw⟩ : ∃ w, w = a ^ n * m * (a ^ n)⁻¹ * m⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hm
  have hc := Subgroup.mem_center_iff.mp hm
  have h1 : a ^ n * (m * y * m⁻¹) * (a ^ n)⁻¹ =
      w * (m * (a ^ n * y * (a ^ n)⁻¹) * m⁻¹) * w⁻¹ := by
    rw [hw]; group
  rw [h1, ← hc, mul_inv_cancel_right]

omit [TopologicalSpace G] in
/-- Two contracted lifts of one point agree when the kernel is central. -/
theorem IsContractedLift.unique [IsTopologicalGroup E] [T2Space E]
    (hker : π.ker ≤ Subgroup.center E) {a y z : E} {x : G}
    (hy : IsContractedLift π a y x) (hz : IsContractedLift π a z x) : y = z := by
  have hk : y⁻¹ * z ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hy.1, hz.1, inv_mul_cancel]
  have hc := Subgroup.mem_center_iff.mp (hker hk)
  have heq : ∀ n : ℕ, (a ^ n * y * (a ^ n)⁻¹) * (y⁻¹ * z) = a ^ n * z * (a ^ n)⁻¹ := by
    intro n
    have h2 : a ^ n * z * (a ^ n)⁻¹ = a ^ n * (y * (y⁻¹ * z)) * (a ^ n)⁻¹ := by group
    rw [h2, conj_pow_mul, hc (a ^ n), mul_inv_cancel_right]
  have h1 := (hy.2.mul_const (y⁻¹ * z)).congr heq
  have := tendsto_nhds_unique h1 hz.2
  rwa [one_mul, inv_mul_eq_one] at this

omit [TopologicalSpace G] [TopologicalSpace E] in
/-- On a sheet `W` through which `π` is injective, a chain of conjugates whose projections stay
in the projection of `W ∩ a⁻¹ W a` stays in `W ∩ a⁻¹ W a`. -/
theorem conj_pow_mem_of_injOn {W : Set E} (hinj : InjOn π W) (a y : E)
    (hy : y ∈ W ∩ (fun z => a * z * a⁻¹) ⁻¹' W)
    (h : ∀ n : ℕ, π (a ^ n * y * (a ^ n)⁻¹) ∈ π '' (W ∩ (fun z => a * z * a⁻¹) ⁻¹' W)) :
    ∀ n : ℕ, a ^ n * y * (a ^ n)⁻¹ ∈ W ∩ (fun z => a * z * a⁻¹) ⁻¹' W := by
  intro n
  induction n with
  | zero => simpa using hy
  | succ n ih =>
    obtain ⟨w, hw, hpw⟩ := h (n + 1)
    have hrw : a ^ (n + 1) * y * (a ^ (n + 1))⁻¹ = a * (a ^ n * y * (a ^ n)⁻¹) * a⁻¹ := by
      rw [pow_succ', mul_inv_rev]; simp only [mul_assoc]
    rw [hrw] at hpw ⊢
    have : w = a * (a ^ n * y * (a ^ n)⁻¹) * a⁻¹ := hinj hw.1 ih.2 hpw
    rw [← this]; exact hw

/-- A chain as in `conj_pow_mem_of_injOn` whose projections tend to the identity tends to the
identity. -/
theorem tendsto_conj_pow_of_injOn [IsTopologicalGroup E] {W : Set E} (hWo : IsOpen W)
    (h1 : (1 : E) ∈ W) (hinj : InjOn π W) (hopen : IsOpenMap π) {a y : E}
    (hy : y ∈ W ∩ (fun z => a * z * a⁻¹) ⁻¹' W)
    (h : ∀ n : ℕ, π (a ^ n * y * (a ^ n)⁻¹) ∈ π '' (W ∩ (fun z => a * z * a⁻¹) ⁻¹' W))
    (hc : Tendsto (fun n : ℕ => π (a ^ n * y * (a ^ n)⁻¹)) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => a ^ n * y * (a ^ n)⁻¹) atTop (𝓝 1) := by
  have hW'o : IsOpen (W ∩ (fun z => a * z * a⁻¹) ⁻¹' W) :=
    hWo.inter (hWo.preimage (by fun_prop))
  have h1' : (1 : E) ∈ W ∩ (fun z => a * z * a⁻¹) ⁻¹' W := ⟨h1, by simpa using h1⟩
  have hmem := conj_pow_mem_of_injOn hinj a y hy h
  rw [(nhds_basis_opens (1 : E)).tendsto_right_iff]
  rintro V ⟨h1V, hVo⟩
  have hO : π '' ((W ∩ (fun z => a * z * a⁻¹) ⁻¹' W) ∩ V) ∈ 𝓝 (1 : G) :=
    (hopen _ (hW'o.inter hVo)).mem_nhds ⟨1, ⟨h1', h1V⟩, map_one π⟩
  filter_upwards [hc hO] with n hn
  obtain ⟨w, hw, hpw⟩ := hn
  have : w = a ^ n * y * (a ^ n)⁻¹ := hinj hw.1.1 (hmem n).1 hpw
  exact this ▸ hw.2

/-- Every point contracted by the powers of `π a` has a contracted lift. -/
theorem exists_isContractedLift [IsTopologicalGroup E] {W : Set E} (hWo : IsOpen W)
    (h1 : (1 : E) ∈ W) (hinj : InjOn π W) (hopen : IsOpenMap π) (a : E) {x : G}
    (hx : Tendsto (fun n : ℕ => π a ^ n * x * (π a ^ n)⁻¹) atTop (𝓝 1)) :
    ∃ y, IsContractedLift π a y x := by
  have hW'o : IsOpen (W ∩ (fun z => a * z * a⁻¹) ⁻¹' W) :=
    hWo.inter (hWo.preimage (by fun_prop))
  have h1' : (1 : E) ∈ W ∩ (fun z => a * z * a⁻¹) ⁻¹' W := ⟨h1, by simpa using h1⟩
  have hO : π '' (W ∩ (fun z => a * z * a⁻¹) ⁻¹' W) ∈ 𝓝 (1 : G) :=
    (hopen _ hW'o).mem_nhds ⟨1, h1', map_one π⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx hO)
  obtain ⟨yN, hyN, hpyN⟩ := hN N le_rfl
  have hproj : ∀ k : ℕ, π (a ^ k * yN * (a ^ k)⁻¹) =
      π a ^ (k + N) * x * (π a ^ (k + N))⁻¹ := by
    intro k
    simp only [map_mul, map_inv, map_pow, hpyN, pow_add, mul_inv_rev, mul_assoc]
  have ht := tendsto_conj_pow_of_injOn hWo h1 hinj hopen hyN
    (fun k => by rw [hproj]; exact hN _ (Nat.le_add_left N k))
    (by simp only [hproj]; exact (tendsto_add_atTop_iff_nat N).mpr hx)
  refine ⟨(a ^ N)⁻¹ * yN * a ^ N, ?_, ?_⟩
  · simp only [map_mul, map_inv, map_pow, hpyN]; group
  · refine (tendsto_add_atTop_iff_nat N).mp (ht.congr fun k => ?_)
    rw [pow_add]; group

/-- The values of an equivariant lift at contracted points are contracted lifts. -/
theorem IsEquivariantLift.isContractedLift {P U : Subgroup G} {s : U →* E}
    (hs : IsEquivariantLift π P U s) {a : E} (ha : π a ∈ P) (x : U)
    (hx : Tendsto (fun n : ℕ => π a ^ n * x.val * (π a ^ n)⁻¹) atTop (𝓝 1)) :
    IsContractedLift π a (s x) x.val := by
  refine ⟨hs.1.2 x, ?_⟩
  choose y hy1 hy2 using fun n : ℕ => hs.2 (a ^ n) (by rw [map_pow]; exact pow_mem ha n) x
  have hy : Tendsto y atTop (𝓝 1) := by
    rw [tendsto_subtype_rng]
    refine hx.congr fun n => ?_
    rw [hy1, map_pow]
  have := (hs.1.1.tendsto 1).comp hy
  rw [map_one] at this
  exact this.congr fun n => hy2 n

/-- Equivariant lifts are unique over a subgroup contracted by an element of `P`. -/
theorem IsEquivariantLift.eq [IsTopologicalGroup E] [T2Space E]
    (hker : π.ker ≤ Subgroup.center E) {P U : Subgroup G} {a : E} (ha : π a ∈ P)
    (hpt : ∀ x : U, Tendsto (fun n : ℕ => π a ^ n * x.val * (π a ^ n)⁻¹) atTop (𝓝 1))
    {s t : U →* E} (hs : IsEquivariantLift π P U s) (ht : IsEquivariantLift π P U t) :
    s = t :=
  MonoidHom.ext fun x =>
    (hs.isContractedLift ha x (hpt x)).unique hker (ht.isContractedLift ha x (hpt x))

section Construction

variable [IsTopologicalGroup G] [IsTopologicalGroup E] [T2Space E]

/-- **Existence of the equivariant lift.** Suppose `P` normalizes `U` and `g` contracts `U`
jointly in the point. If every element of `P` is a product of an element of `U` and an element
commuting with `g`, the contracted lifts for a lift of `g` define an equivariant lift on `U`. -/
theorem exists_isEquivariantLift_of_contracting (hπ : LocalCoverProperties π)
    {P U : Subgroup G} (hPU : P ≤ Subgroup.normalizer (U : Set G)) {g : G}
    (hcon : ∀ x : U, Tendsto (fun p : ℕ × U => g ^ p.1 * p.2.val * (g ^ p.1)⁻¹)
      (atTop ×ˢ 𝓝 x) (𝓝 1))
    (hdec : ∀ p ∈ P, ∃ u ∈ U, ∃ m : G, Commute m g ∧ p = u * m) :
    ∃ s : U →* E, IsEquivariantLift π P U s := by
  have hpt : ∀ x : U, Tendsto (fun n : ℕ => g ^ n * x.val * (g ^ n)⁻¹) atTop (𝓝 1) :=
    fun x => (hcon x).comp (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨a, ha⟩ := hπ.1.surjective g
  obtain ⟨e, he1, he⟩ := hπ.1.isLocalHomeomorph 1
  have hinj : InjOn π e.source := he.symm ▸ e.injOn
  have hopen : IsOpenMap π := hπ.1.isLocalHomeomorph.isOpenMap
  have hker := hπ.1.ker_le_center
  have hlift (x : U) : ∃ y, IsContractedLift π a y x.val :=
    exists_isContractedLift e.open_source he1 hinj hopen a (by rw [ha]; exact hpt x)
  choose s₀ hs₀ using hlift
  have hmul (x y : U) : s₀ (x * y) = s₀ x * s₀ y := by
    refine (hs₀ (x * y)).unique hker ⟨?_, ?_⟩
    · rw [map_mul, (hs₀ x).1, (hs₀ y).1]; rfl
    · have := ((hs₀ x).2.mul (hs₀ y).2).congr fun n => (conj_pow_mul a (s₀ x) (s₀ y) n).symm
      rwa [mul_one] at this
  let s : U →* E := MonoidHom.mk' s₀ hmul
  have hsx (x : U) : s x = s₀ x := rfl
  -- Equivariance.
  have hequiv : ∀ b : E, π b ∈ P → ∀ x : U,
      ∃ y : U, y.val = π b * x.val * (π b)⁻¹ ∧ s y = b * s x * b⁻¹ := by
    intro b hb x
    refine ⟨⟨π b * x.val * (π b)⁻¹, ((Subgroup.mem_normalizer_iff (H := U)).mp (hPU hb) x).mp x.2⟩,
      rfl, ?_⟩
    rw [hsx]
    refine (hs₀ _).unique hker ⟨by simp [(hs₀ x).1, hsx], ?_⟩
    obtain ⟨u, hu, m, hm, hbm⟩ := hdec (π b) hb
    set su := s₀ ⟨u, hu⟩ with hsu
    set m' := su⁻¹ * b with hm'
    have hbsu : b = su * m' := by rw [hm']; group
    have hpm' : π m' = m := by
      rw [hm', map_mul, map_inv, hsu, (hs₀ ⟨u, hu⟩).1, hbm]; group
    have hcent (n : ℕ) : a ^ n * m' * (a ^ n)⁻¹ * m'⁻¹ ∈ Subgroup.center E := by
      refine hker ?_
      rw [MonoidHom.mem_ker]
      simp only [map_mul, map_inv, map_pow, ha, hpm']
      rw [← (hm.pow_right n).eq]; group
    have hZ : Tendsto (fun n : ℕ => a ^ n * (m' * s₀ x * m'⁻¹) * (a ^ n)⁻¹) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := m')).mul ((hs₀ x).2) |>.mul
        (tendsto_const_nhds (x := m'⁻¹))
      rw [mul_one, mul_inv_cancel] at this
      exact this.congr fun n => (conj_pow_conj_of_mem_center (s₀ x) n (hcent n)).symm
    have hU := (hs₀ ⟨u, hu⟩).2
    rw [← hsu] at hU
    have := (hU.mul hZ).mul hU.inv
    rw [mul_one, inv_one, mul_one] at this
    refine this.congr fun n => ?_
    rw [hsx, hbsu]; group
  -- Continuity at the identity.
  have hcont : Continuous s := by
    refine continuous_of_continuousAt_one s ?_
    rw [ContinuousAt, map_one, (nhds_basis_opens (1 : E)).tendsto_right_iff]
    rintro V ⟨h1V, hVo⟩
    set W' := e.source ∩ (fun z => a * z * a⁻¹) ⁻¹' e.source with hW'
    have hW'o : IsOpen W' := e.open_source.inter (e.open_source.preimage (by fun_prop))
    have h1' : (1 : E) ∈ W' := ⟨he1, by simpa using he1⟩
    have hO : π '' (W' ∩ V) ∈ 𝓝 (1 : G) :=
      (hopen _ (hW'o.inter hVo)).mem_nhds ⟨1, ⟨h1', h1V⟩, map_one π⟩
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := eventually_prod_iff.mp (hcon 1 hO)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpa
    have hfin (n : ℕ) : ∀ᶠ x : U in 𝓝 1, g ^ n * x.val * (g ^ n)⁻¹ ∈ π '' (W' ∩ V) := by
      have hc : Continuous fun x : U => g ^ n * x.val * (g ^ n)⁻¹ := by fun_prop
      have := hc.tendsto 1
      simp only [OneMemClass.coe_one, mul_one, mul_inv_cancel] at this
      exact this hO
    have hall : ∀ᶠ x : U in 𝓝 1, ∀ n : ℕ, g ^ n * x.val * (g ^ n)⁻¹ ∈ π '' (W' ∩ V) := by
      have h2 : ∀ᶠ x : U in 𝓝 1, ∀ n ∈ Set.Iio N,
          g ^ n * x.val * (g ^ n)⁻¹ ∈ π '' (W' ∩ V) :=
        (Filter.eventually_all_finite (Set.finite_Iio N)).mpr fun n _ => hfin n
      filter_upwards [h2, hpb] with x hx2 hxb n
      rcases lt_or_ge n N with h | h
      · exact hx2 n h
      · exact hp (hN n h) hxb
    filter_upwards [hall] with x hx
    obtain ⟨y₀, hy₀, hpy₀⟩ : x.val ∈ π '' (W' ∩ V) := by simpa using hx 0
    have hproj (n : ℕ) : π (a ^ n * y₀ * (a ^ n)⁻¹) = g ^ n * x.val * (g ^ n)⁻¹ := by
      simp only [map_mul, map_inv, map_pow, ha, hpy₀]
    have hy₀c : IsContractedLift π a y₀ x.val := by
      refine ⟨hpy₀, tendsto_conj_pow_of_injOn e.open_source he1 hinj hopen hy₀.1
        (fun n => ?_) ?_⟩
      · rw [hproj]; exact image_mono inter_subset_left (hx n)
      · simp only [hproj]; exact hpt x
    show s x ∈ V
    rw [hsx, (hs₀ x).unique hker hy₀c]
    exact hy₀.2
  exact ⟨s, ⟨hcont, fun x => (hs₀ x).1⟩, hequiv⟩

/-- **The canonical lift** (Kaplan–Szpruch §2; Mœglin–Waldspurger, Appendix I, Proposition (a),
proved here by contraction). Under the hypotheses
of `exists_isEquivariantLift_of_contracting` with `g ∈ P`, `U` has a unique equivariant lift,
and for every `a : E` its transport by conjugation with `a` is the unique equivariant lift of
the conjugate pair. -/
theorem hasCanonicalLift_of_contracting (hπ : LocalCoverProperties π)
    {P U : Subgroup G} (hPU : P ≤ Subgroup.normalizer (U : Set G)) {g : G} (hg : g ∈ P)
    (hcon : ∀ x : U, Tendsto (fun p : ℕ × U => g ^ p.1 * p.2.val * (g ^ p.1)⁻¹)
      (atTop ×ˢ 𝓝 x) (𝓝 1))
    (hdec : ∀ p ∈ P, ∃ u ∈ U, ∃ m : G, Commute m g ∧ p = u * m) :
    HasCanonicalLift π P U := by
  have hpt : ∀ x : U, Tendsto (fun n : ℕ => g ^ n * x.val * (g ^ n)⁻¹) atTop (𝓝 1) :=
    fun x => (hcon x).comp (tendsto_id.prodMk tendsto_const_nhds)
  obtain ⟨a, ha⟩ := hπ.1.surjective g
  have hker := hπ.1.ker_le_center
  have hpt' : ∀ x : U, Tendsto (fun n : ℕ => π a ^ n * x.val * (π a ^ n)⁻¹) atTop (𝓝 1) := by
    rw [ha]; exact hpt
  have hPa : π a ∈ P := ha ▸ hg
  obtain ⟨s, hs⟩ := exists_isEquivariantLift_of_contracting hπ hPU hcon hdec
  refine ⟨⟨s, hs, fun t ht => (hs.eq hker hPa hpt' ht).symm⟩, fun a' => ?_⟩
  intro c
  obtain ⟨A, hA⟩ : ∃ A, A = a' * a * a'⁻¹ := ⟨_, rfl⟩
  have hAP : π A ∈ P.map c :=
    Subgroup.mem_map.mpr ⟨π a, hPa, by rw [hA, map_mul, map_mul, map_inv]; rfl⟩
  have hptc : ∀ y : U.map c,
      Tendsto (fun n : ℕ => π A ^ n * y.val * (π A ^ n)⁻¹) atTop (𝓝 1) := by
    intro y
    obtain ⟨x, hx, hxy⟩ := Subgroup.mem_map.mp y.2
    have h := ((tendsto_const_nhds (x := π a')).mul (hpt' ⟨x, hx⟩)).mul
      (tendsto_const_nhds (x := (π a')⁻¹))
    rw [mul_one, mul_inv_cancel] at h
    refine h.congr fun n => ?_
    rw [← hxy, hA, map_mul, map_mul, map_inv, conj_pow]
    simp only [c, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group
  -- The transport of `s`.
  have hinjc : Function.Injective c := (MulAut.conj (π a')).injective
  let φ := U.equivMapOfInjective c hinjc
  have hφ (x : U) : (φ x).val = π a' * x.val * (π a')⁻¹ := rfl
  have hψ (y : U.map c) : (φ.symm y).val = (π a')⁻¹ * y.val * π a' := by
    have := congrArg Subtype.val (φ.apply_symm_apply y)
    rw [hφ] at this
    rw [← this]; group
  have hψc : Continuous (φ.symm : U.map c → U) := by
    refine continuous_induced_rng.mpr ?_
    have : (Subtype.val ∘ (φ.symm : U.map c → U)) = fun y => (π a')⁻¹ * y.val * π a' :=
      funext hψ
    rw [this]; fun_prop
  let t : U.map c →* E := (MulAut.conj a').toMonoidHom.comp (s.comp φ.symm.toMonoidHom)
  have ht (y : U.map c) : t y = a' * s (φ.symm y) * a'⁻¹ := rfl
  have htl : IsEquivariantLift π (P.map c) (U.map c) t := by
    refine ⟨⟨?_, fun y => ?_⟩, fun b hb y => ?_⟩
    · have : (t : U.map c → E) = fun y => a' * s (φ.symm y) * a'⁻¹ := funext ht
      rw [this]
      exact (continuous_const.mul (hs.1.1.comp hψc)).mul continuous_const
    · rw [ht, map_mul, map_mul, map_inv, hs.1.2, hψ]; group
    · obtain ⟨p, hp, hpb⟩ := Subgroup.mem_map.mp hb
      have hb' : π (a'⁻¹ * b * a') = p := by
        rw [map_mul, map_mul, map_inv, ← hpb]
        simp only [c, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      obtain ⟨x', hx'1, hx'2⟩ := hs.2 (a'⁻¹ * b * a') (hb' ▸ hp) (φ.symm y)
      refine ⟨φ x', ?_, ?_⟩
      · rw [hφ, hx'1, hb', hψ, ← hpb]
        simp only [c, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      · rw [ht, ht, φ.symm_apply_apply, hx'2]; group
  refine ⟨⟨t, htl, fun t' ht' => (htl.eq hker hAP hptc ht').symm⟩, ?_⟩
  intro s₁ t₁ hs₁ ht₁ x
  refine (ht₁.isContractedLift hAP _ (hptc _)).unique hker ⟨?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hs₁.1.2]; rfl
  · have h := ((tendsto_const_nhds (x := a')).mul
      (hs₁.isContractedLift hPa x (hpt' x)).2).mul (tendsto_const_nhds (x := a'⁻¹))
    rw [mul_one, mul_inv_cancel] at h
    refine h.congr fun n => ?_
    rw [hA, conj_pow]; group

end Construction

end Contracted

end Langlands.Covering.KaplanSzpruch
