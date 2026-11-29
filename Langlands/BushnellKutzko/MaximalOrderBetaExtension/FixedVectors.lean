import Langlands.BushnellKutzko.BetaExtensionTwist.HeisenbergTrace

/-! # Fixed vectors of a Heisenberg-type representation under an Iwahori factorization -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

universe uG uW uΓ

section FixedSubspace

variable {G : Type uG} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The vectors of `W` fixed by every element of `J₁ ∩ K`, for a representation `η` of the
subgroup `J₁` and any subgroup `K` of the ambient group. -/
def fixedSubspace {J₁ : Subgroup G} (η : Representation ℂ J₁ W) (K : Subgroup G) :
    Submodule ℂ W where
  carrier := {w | ∀ j : J₁, (j : G) ∈ K → η j w = w}
  add_mem' {v w} hv hw j hj := by rw [map_add, hv j hj, hw j hj]
  zero_mem' j _ := map_zero _
  smul_mem' c w hw j hj := by rw [map_smul, hw j hj]

theorem mem_fixedSubspace {J₁ : Subgroup G} {η : Representation ℂ J₁ W} {K : Subgroup G}
    {w : W} : w ∈ fixedSubspace η K ↔ ∀ j : J₁, (j : G) ∈ K → η j w = w :=
  Iff.rfl

/-- If `m⁻¹ k m ∈ K` for all `m ∈ M` and `k ∈ K`, then `η(m)`, `m ∈ J₁ ∩ M`, preserves the
vectors fixed by `J₁ ∩ K`. -/
theorem fixedSubspace_stable {J₁ : Subgroup G} (η : Representation ℂ J₁ W) {K M : Subgroup G}
    (hMK : ∀ m ∈ M, ∀ k ∈ K, m⁻¹ * k * m ∈ K) (m : J₁) (hm : (m : G) ∈ M) {w : W}
    (hw : w ∈ fixedSubspace η K) : η m w ∈ fixedSubspace η K := by
  intro j hj
  have hconj : ((m⁻¹ * j * m : J₁) : G) ∈ K := by
    simpa using hMK _ hm _ hj
  have h : η j (η m w) = η m (η (m⁻¹ * j * m) w) := by
    simp only [← Module.End.mul_apply, ← map_mul]
    congr 2
    group
  rw [h, hw _ hconj]

end FixedSubspace

section Average

variable {Γ : Type uΓ} [Group Γ] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

/-- If a representation is trivial on a normal subgroup of finite index and has trace zero off
it, then its invariants have dimension `dim W / [Γ : D]`. -/
theorem finrank_invariants_mul_index_of_trace_support (ρ : Representation ℂ Γ W)
    (D : Subgroup Γ) [D.Normal] [D.FiniteIndex] (htriv : ∀ g ∈ D, ρ g = 1)
    (hzero : ∀ g ∉ D, ρ.character g = 0) :
    Module.finrank ℂ ρ.invariants * D.index = Module.finrank ℂ W := by
  classical
  let Q := Γ ⧸ D
  let : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  let ρQ := ρ.ofQuotient D
  let : Fintype Q := Fintype.ofFinite Q
  have hcard : (Nat.card Q : ℂ) ≠ 0 := by exact_mod_cast D.index_ne_zero_of_finite
  let : Invertible (Nat.card Q : ℂ) := invertibleOfNonzero hcard
  have hchar : ∑ q : Q, ρQ.character q = (Module.finrank ℂ W : ℂ) := by
    rw [← Representation.char_one ρQ]
    refine Finset.sum_eq_single 1 (fun q _ hq => ?_) (fun he => (he (Finset.mem_univ 1)).elim)
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
    change ρ.character g = 0
    exact hzero g fun hg => hq ((QuotientGroup.eq_one_iff g).mpr hg)
  have hfixed : ρQ.invariants = ρ.invariants := by
    ext f
    rw [Representation.mem_invariants, Representation.mem_invariants]
    constructor
    · intro hf g
      exact hf (QuotientGroup.mk' D g)
    · intro hf q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
      exact hf g
  have h := Representation.card_inv_mul_sum_char_eq_finrank ρQ
  rw [hchar, hfixed] at h
  have hmul := ((inv_mul_eq_iff_eq_mul₀ hcard).mp h).symm
  rw [mul_comm] at hmul
  exact_mod_cast hmul

end Average

section Projection

variable {Γ : Type uΓ} [Group Γ] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The average `[Γ : D]⁻¹ ∑_{γ ∈ Γ/D} ρ(γ)` of a representation trivial on a normal subgroup `D`
of finite index. It maps `W` into the invariants and is the identity on them
(`quotientAverage_mem`, `quotientAverage_eq_self`). -/
def quotientAverage (ρ : Representation ℂ Γ W) (D : Subgroup Γ) [D.Normal] [D.FiniteIndex]
    (htriv : ∀ g ∈ D, ρ g = 1) : W →ₗ[ℂ] W :=
  haveI : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  letI : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  letI : Invertible (Fintype.card (Γ ⧸ D) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  (ρ.ofQuotient D).averageMap

variable (ρ : Representation ℂ Γ W) (D : Subgroup Γ) [D.Normal] [D.FiniteIndex]
  (htriv : ∀ g ∈ D, ρ g = 1)

theorem quotientAverage_mem (w : W) : quotientAverage ρ D htriv w ∈ ρ.invariants := by
  have : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  let : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  let : Invertible (Fintype.card (Γ ⧸ D) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  intro g
  have h := (ρ.ofQuotient D).averageMap_invariant w (g : Γ ⧸ D)
  rwa [Representation.ofQuotient_coe_apply] at h

theorem quotientAverage_eq_self {w : W} (hw : w ∈ ρ.invariants) :
    quotientAverage ρ D htriv w = w := by
  have : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  let : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  let : Invertible (Fintype.card (Γ ⧸ D) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  refine (ρ.ofQuotient D).averageMap_id w (fun q => ?_)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
  exact hw g

/-- A linear map `A` with `A ∘ ρ(γ) = A` for all `γ` satisfies `A ∘ π = A` for the average `π`. -/
theorem comp_quotientAverage {W' : Type*} [AddCommGroup W'] [Module ℂ W'] (A : W →ₗ[ℂ] W')
    (hA : ∀ g, A ∘ₗ ρ g = A) : A ∘ₗ quotientAverage ρ D htriv = A := by
  have : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  let : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  let : Invertible (Fintype.card (Γ ⧸ D) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have hq : ∀ (q : Γ ⧸ D) (w : W), A (ρ.ofQuotient D q w) = A w := by
    intro q w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective D q
    exact LinearMap.congr_fun (hA g) w
  ext w
  change A ((ρ.ofQuotient D).averageMap w) = A w
  simp only [Representation.averageMap, GroupAlgebra.average, map_smul, map_sum,
    Representation.asAlgebraHom_of, LinearMap.smul_apply, LinearMap.sum_apply, hq,
    Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]

/-- The average absorbs `ρ(γ)` on the right. -/
theorem quotientAverage_comp (g : Γ) :
    quotientAverage ρ D htriv ∘ₗ ρ g = quotientAverage ρ D htriv := by
  have : Representation.IsTrivial (ρ.comp D.subtype) := ⟨fun g => htriv g g.property⟩
  let : Fintype (Γ ⧸ D) := Fintype.ofFinite _
  let : Invertible (Fintype.card (Γ ⧸ D) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  change Representation.asAlgebraHom (ρ.ofQuotient D) (GroupAlgebra.average ℂ (Γ ⧸ D)) *
    ρ.ofQuotient D (g : Γ ⧸ D) = _
  rw [← Representation.asAlgebraHom_single_one, ← map_mul, GroupAlgebra.mul_average_right]
  rfl

end Projection

section Heisenberg

variable {G : Type uG} [Group G] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W]

/-- The index `[J₁ ∩ K : H₁ ∩ K]` computed inside `J₁`. -/
private theorem relIndex_subgroupOf_eq {J₁ H₁ : Subgroup G} (K : Subgroup G) :
    ((H₁.subgroupOf J₁).subgroupOf (K.subgroupOf J₁)).index = H₁.relIndex (J₁ ⊓ K) := by
  change (H₁.subgroupOf J₁).relIndex (K.subgroupOf J₁) = _
  rw [← Subgroup.inf_subgroupOf_left K J₁, Subgroup.relIndex_subgroupOf inf_le_left]

/-- **Dimension of the fixed vectors.** Let `η` be a finite-dimensional irreducible
representation of `J₁` acting on a subgroup `H₁ ≤ J₁`, normal in `J₁`, by the scalars of a
character `θ`, with `(dim η)² = [J₁ : H₁]`. If `θ`
is trivial on `H₁ ∩ K`, then the vectors fixed by `J₁ ∩ K` have dimension
`dim η / [J₁ ∩ K : H₁ ∩ K]`. -/
theorem finrank_fixedSubspace_mul_relIndex {J₁ H₁ : Subgroup G} (hHJ : H₁ ≤ J₁)
    [hN : (H₁.subgroupOf J₁).Normal] (η : Representation ℂ J₁ W) [η.IsIrreducible]
    (θ : H₁ →* ℂˣ)
    (hscalar : ∀ h : H₁, η (Subgroup.inclusion hHJ h) = (θ h : ℂ) • LinearMap.id)
    (hdim : Module.finrank ℂ W ^ 2 = H₁.relIndex J₁) (K : Subgroup G)
    (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1) :
    Module.finrank ℂ (fixedSubspace η K) * H₁.relIndex (J₁ ⊓ K) = Module.finrank ℂ W := by
  classical
  have : Nontrivial W := IsSimpleModule.nontrivial ℂ[J₁] η.asModule
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  let Bt : Subgroup J₁ := K.subgroupOf J₁
  let N₀ : Subgroup J₁ := H₁.subgroupOf J₁
  let D : Subgroup Bt := N₀.subgroupOf Bt
  have : D.Normal := hN.subgroupOf Bt
  have hindex : D.index = H₁.relIndex (J₁ ⊓ K) := relIndex_subgroupOf_eq K
  have hJne : H₁.relIndex J₁ ≠ 0 := by
    rw [← hdim]
    exact pow_ne_zero 2 hpos.ne'
  have hDne : D.index ≠ 0 := by
    rw [hindex]
    exact fun h => hJne (Subgroup.relIndex_eq_zero_of_le_right inf_le_left h)
  have : D.FiniteIndex := ⟨hDne⟩
  let θ' : N₀ →* ℂˣ := θ.comp (Subgroup.subgroupOfEquivOfLe hHJ).toMonoidHom
  have hscalar' : ∀ n : N₀, η n = (θ' n : ℂ) • LinearMap.id := by
    intro n
    exact hscalar (Subgroup.subgroupOfEquivOfLe hHJ n)
  let ρ : Representation ℂ Bt W := η.comp Bt.subtype
  have hinv : ρ.invariants = fixedSubspace η K := by
    ext w
    rw [Representation.mem_invariants, mem_fixedSubspace]
    constructor
    · intro hw j hj
      exact hw ⟨j, hj⟩
    · intro hw b
      exact hw b b.property
  have htriv : ∀ b ∈ D, ρ b = 1 := by
    intro b hb
    change η (b : J₁) = 1
    have h1 := hscalar' ⟨b, hb⟩
    have h2 : θ' ⟨b, hb⟩ = 1 := hθK _ b.property
    rw [h2, Units.val_one, one_smul] at h1
    exact h1
  have hzero : ∀ b ∉ D, ρ.character b = 0 := by
    intro b hb
    exact character_eq_zero_of_scalar_index η N₀ θ' hscalar' hdim (b : J₁) hb
  have h := finrank_invariants_mul_index_of_trace_support ρ D htriv hzero
  rwa [hinv, hindex] at h

omit [FiniteDimensional ℂ W] in
/-- **Translates of a stable subspace span.** Suppose every element of `J₁` factors as `a m b`
with `a ∈ J₁ ∩ A`, `m ∈ J₁ ∩ M` and `b ∈ J₁ ∩ B`. If a nonzero subspace `Z` is stable under
`J₁ ∩ M` and `J₁ ∩ B`, then the translates `η(a) Z` with `a ∈ J₁ ∩ A` span the irreducible
representation `η`. -/
theorem span_translates_eq_top_of_stable {J₁ : Subgroup G} (η : Representation ℂ J₁ W)
    [η.IsIrreducible] {A M B : Subgroup G}
    (hdecomp : ∀ j ∈ J₁, ∃ a ∈ J₁ ⊓ A, ∃ m ∈ J₁ ⊓ M, ∃ b ∈ J₁ ⊓ B, a * m * b = j)
    (Z : Submodule ℂ W) (hZB : ∀ b : J₁, (b : G) ∈ B → ∀ z ∈ Z, η b z ∈ Z)
    (hZM : ∀ m : J₁, (m : G) ∈ M → ∀ z ∈ Z, η m z ∈ Z) (hZ : Z ≠ ⊥) :
    Submodule.span ℂ {w | ∃ a : J₁, (a : G) ∈ A ∧ ∃ z ∈ Z, η a z = w} = ⊤ := by
  set S : Set W := {w | ∃ a : J₁, (a : G) ∈ A ∧ ∃ z ∈ Z, η a z = w}
  set Y := Submodule.span ℂ S
  have hstable : ∀ j : J₁, ∀ v ∈ Y, η j v ∈ Y := by
    intro j v hv
    have hle : Y.map (η j) ≤ Y := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, z, hz, rfl⟩, rfl⟩
      obtain ⟨a', ha', m', hm', b', hb', he⟩ := hdecomp ((j * a : J₁) : G) (j * a).property
      rw [Subgroup.mem_inf] at ha' hm' hb'
      apply Submodule.subset_span
      refine ⟨⟨a', ha'.1⟩, ha'.2, η ⟨m', hm'.1⟩ (η ⟨b', hb'.1⟩ z),
        hZM _ hm'.2 _ (hZB _ hb'.2 z hz), ?_⟩
      have hja : j * a = ⟨a', ha'.1⟩ * ⟨m', hm'.1⟩ * ⟨b', hb'.1⟩ := Subtype.ext he.symm
      change η ⟨a', ha'.1⟩ (η ⟨m', hm'.1⟩ (η ⟨b', hb'.1⟩ z)) = η j (η a z)
      rw [← Module.End.mul_apply (η j), ← map_mul, hja, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply]
    exact hle ⟨v, hv, rfl⟩
  let Ysub : Subrepresentation η := ⟨Y, fun j v hv => hstable j v hv⟩
  have hZY : Z ≤ Y := fun z hz => Submodule.subset_span ⟨1, Subgroup.one_mem A, z, hz, by simp⟩
  rcases eq_bot_or_eq_top Ysub with h | h
  · exfalso
    apply hZ
    rw [eq_bot_iff]
    intro z hz
    have hz' : z ∈ Ysub := hZY hz
    rw [h] at hz'
    exact hz'
  · rw [eq_top_iff]
    intro w _
    have hw : w ∈ (⊤ : Subrepresentation η) := trivial
    rw [← h] at hw
    exact hw

omit [FiniteDimensional ℂ W] in
/-- **Translates of the fixed vectors span.** Suppose every element of `J₁` factors as `a m b`
with `a ∈ J₁ ∩ A`, `m ∈ J₁ ∩ M` and `b ∈ J₁ ∩ B`. If a nonzero subspace `Z` consists of vectors
fixed by `J₁ ∩ B` and is stable under `J₁ ∩ M`, then the translates `η(a) Z` with `a ∈ J₁ ∩ A`
span the irreducible representation `η`. -/
theorem span_translates_eq_top {J₁ : Subgroup G} (η : Representation ℂ J₁ W) [η.IsIrreducible]
    {A M B : Subgroup G}
    (hdecomp : ∀ j ∈ J₁, ∃ a ∈ J₁ ⊓ A, ∃ m ∈ J₁ ⊓ M, ∃ b ∈ J₁ ⊓ B, a * m * b = j)
    (Z : Submodule ℂ W) (hZB : Z ≤ fixedSubspace η B)
    (hZM : ∀ m : J₁, (m : G) ∈ M → ∀ z ∈ Z, η m z ∈ Z) (hZ : Z ≠ ⊥) :
    Submodule.span ℂ {w | ∃ a : J₁, (a : G) ∈ A ∧ ∃ z ∈ Z, η a z = w} = ⊤ :=
  span_translates_eq_top_of_stable η hdecomp Z
    (fun b hb z hz => by rw [hZB hz b hb]; exact hz) hZM hZ

/-- **Dimension bound from spanning translates.** Suppose the relative index
`[J₁ ∩ A : H₁ ∩ A]` is finite (as a natural number it is nonzero). If the translates `η(a) Z` with
`a ∈ J₁ ∩ A` span `W` and `H₁ ∩ A` fixes `Z` pointwise, then
`dim W ≤ [J₁ ∩ A : H₁ ∩ A] · dim Z`. -/
theorem finrank_le_relIndex_mul_of_span {J₁ H₁ : Subgroup G} (η : Representation ℂ J₁ W)
    {A : Subgroup G} (Z : Submodule ℂ W)
    (hspan : Submodule.span ℂ {w | ∃ a : J₁, (a : G) ∈ A ∧ ∃ z ∈ Z, η a z = w} = ⊤)
    (hfix : ∀ h : J₁, (h : G) ∈ H₁ → (h : G) ∈ A → ∀ z ∈ Z, η h z = z)
    (hfin : H₁.relIndex (J₁ ⊓ A) ≠ 0) :
    Module.finrank ℂ W ≤ H₁.relIndex (J₁ ⊓ A) * Module.finrank ℂ Z := by
  classical
  let At : Subgroup J₁ := A.subgroupOf J₁
  let D : Subgroup At := (H₁.subgroupOf J₁).subgroupOf At
  have hindex : D.index = H₁.relIndex (J₁ ⊓ A) := relIndex_subgroupOf_eq A
  have : D.FiniteIndex := ⟨hindex ▸ hfin⟩
  let Q := At ⧸ D
  let : Fintype Q := Fintype.ofFinite Q
  let Φ : (Q → Z) →ₗ[ℂ] W :=
    ∑ q : Q, (η ((q.out : At) : J₁)).comp (Z.subtype.comp (LinearMap.proj q))
  have hrange : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨a, ha, z, hz, rfl⟩
    let a' : At := ⟨a, ha⟩
    obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul D a'
    refine ⟨Pi.single (QuotientGroup.mk a' : Q) ⟨z, hz⟩, ?_⟩
    have hsum : Φ (Pi.single (QuotientGroup.mk a' : Q) ⟨z, hz⟩) =
        η (((QuotientGroup.mk a' : Q).out : At) : J₁) z := by
      simp only [Φ]
      rw [LinearMap.sum_apply, Finset.sum_eq_single (QuotientGroup.mk a' : Q)]
      · simp
      · intro q _ hq
        simp [Pi.single_eq_of_ne hq]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hsum, hn]
    have hnfix : η (((n : At) : J₁)) z = z :=
      hfix _ (n.property) ((n : At).property) z hz
    change η ((a' : J₁) * ((n : At) : J₁)) z = η a z
    rw [map_mul, Module.End.mul_apply, hnfix]
  have hle := LinearMap.finrank_range_le Φ
  rw [hrange, finrank_top, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hle
  have hcard : Fintype.card Q = H₁.relIndex (J₁ ⊓ A) := by
    rw [← hindex, Subgroup.index, Nat.card_eq_fintype_card]
  rwa [hcard] at hle

/-- An Iwahori-type factorization `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` of a subgroup `J₁` (every
element of `J₁` is such a product), with `m⁻¹ u m ∈ U` and `m⁻¹ l m ∈ L` for all `m ∈ M`,
`u ∈ U`, `l ∈ L`. -/
structure IsIwahoriFactorization (J₁ L M U : Subgroup G) : Prop where
  decomp : ∀ j ∈ J₁, ∃ l ∈ J₁ ⊓ L, ∃ m ∈ J₁ ⊓ M, ∃ u ∈ J₁ ⊓ U, l * m * u = j
  conj_upper : ∀ m ∈ M, ∀ u ∈ U, m⁻¹ * u * m ∈ U
  conj_lower : ∀ m ∈ M, ∀ l ∈ L, m⁻¹ * l * m ∈ L

/-- Inverting the factors turns `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` into
`J₁ = (J₁ ∩ U)(J₁ ∩ M)(J₁ ∩ L)`. -/
theorem IsIwahoriFactorization.symm {J₁ L M U : Subgroup G}
    (h : IsIwahoriFactorization J₁ L M U) : IsIwahoriFactorization J₁ U M L where
  decomp j hj := by
    obtain ⟨l, hl, m, hm, u, hu, he⟩ := h.decomp j⁻¹ (inv_mem hj)
    refine ⟨u⁻¹, inv_mem hu, m⁻¹, inv_mem hm, l⁻¹, inv_mem hl, ?_⟩
    have hj' : j = (l * m * u)⁻¹ := by rw [he, inv_inv]
    rw [hj']
    group
  conj_upper := h.conj_lower
  conj_lower := h.conj_upper

/-- `η` is an irreducible representation of `J₁` acting on the normal subgroup `H₁ ≤ J₁` by the
scalars of a character `θ`, with `(dim η)² = [J₁ : H₁]`: the shape of a Heisenberg
representation (BK93 (5.1.1)). -/
structure IsHeisenbergPair (H₁ J₁ : Subgroup G) (η : Representation ℂ J₁ W) (θ : H₁ →* ℂˣ) :
    Prop where
  le : H₁ ≤ J₁
  normal : (H₁.subgroupOf J₁).Normal
  irreducible : η.IsIrreducible
  scalar : ∀ h : H₁, η (Subgroup.inclusion le h) = (θ h : ℂ) • LinearMap.id
  finrank_sq : Module.finrank ℂ W ^ 2 = H₁.relIndex J₁

namespace IsHeisenbergPair

variable {J₁ H₁ : Subgroup G} {η : Representation ℂ J₁ W} {θ : H₁ →* ℂˣ}

theorem finrank_pos (hη : IsHeisenbergPair H₁ J₁ η θ) : 0 < Module.finrank ℂ W := by
  have := hη.irreducible
  have : Nontrivial W := IsSimpleModule.nontrivial ℂ[J₁] η.asModule
  exact Module.finrank_pos

/-- For a Heisenberg pair on a finite-dimensional space, the dimension formula
`dim η^{J₁ ∩ K} · [J₁ ∩ K : H₁ ∩ K] = dim η` when `θ` is trivial on `H₁ ∩ K`. -/
theorem finrank_fixedSubspace_mul (hη : IsHeisenbergPair H₁ J₁ η θ) (K : Subgroup G)
    (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1) :
    Module.finrank ℂ (fixedSubspace η K) * H₁.relIndex (J₁ ⊓ K) = Module.finrank ℂ W := by
  have := hη.irreducible
  have := hη.normal
  exact finrank_fixedSubspace_mul_relIndex hη.le η θ hη.scalar hη.finrank_sq K hθK

theorem relIndex_ne_zero (hη : IsHeisenbergPair H₁ J₁ η θ) (K : Subgroup G)
    (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1) : H₁.relIndex (J₁ ⊓ K) ≠ 0 := by
  intro h0
  have h := hη.finrank_fixedSubspace_mul K hθK
  rw [h0, mul_zero] at h
  exact hη.finrank_pos.ne' h.symm

theorem fixedSubspace_ne_bot (hη : IsHeisenbergPair H₁ J₁ η θ) (K : Subgroup G)
    (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1) : fixedSubspace η K ≠ ⊥ := by
  intro h0
  have h := hη.finrank_fixedSubspace_mul K hθK
  rw [h0, finrank_bot, zero_mul] at h
  exact hη.finrank_pos.ne' h.symm

omit [FiniteDimensional ℂ W] in
/-- Elements of `H₁ ∩ K` act trivially when `θ` is trivial on `H₁ ∩ K`. -/
theorem apply_eq_self (hη : IsHeisenbergPair H₁ J₁ η θ) {K : Subgroup G}
    (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1) (h : J₁) (hH : (h : G) ∈ H₁) (hK : (h : G) ∈ K)
    (w : W) : η h w = w := by
  have hs := hη.scalar ⟨h, hH⟩
  have hinc : Subgroup.inclusion hη.le ⟨h, hH⟩ = h := Subtype.ext rfl
  rw [hinc, hθK ⟨h, hH⟩ hK, Units.val_one, one_smul] at hs
  rw [hs, LinearMap.id_apply]

private theorem relIndex_upper_le_lower (hη : IsHeisenbergPair H₁ J₁ η θ) {L M U : Subgroup G}
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) : H₁.relIndex (J₁ ⊓ U) ≤ H₁.relIndex (J₁ ⊓ L) := by
  have := hη.irreducible
  have hspan := span_translates_eq_top η hI.decomp (fixedSubspace η U) le_rfl
    (fun m hm z hz => fixedSubspace_stable η hI.conj_upper m hm hz)
    (hη.fixedSubspace_ne_bot U hθU)
  have hle := finrank_le_relIndex_mul_of_span η (fixedSubspace η U) hspan
    (fun h hH hL z _ => hη.apply_eq_self hθL h hH hL z) (hη.relIndex_ne_zero L hθL)
  have hdim := hη.finrank_fixedSubspace_mul U hθU
  have hpos := hη.finrank_pos
  have key : Module.finrank ℂ W * H₁.relIndex (J₁ ⊓ U) ≤
      Module.finrank ℂ W * H₁.relIndex (J₁ ⊓ L) := by
    calc Module.finrank ℂ W * H₁.relIndex (J₁ ⊓ U)
        ≤ H₁.relIndex (J₁ ⊓ L) * Module.finrank ℂ (fixedSubspace η U) *
            H₁.relIndex (J₁ ⊓ U) := Nat.mul_le_mul_right _ hle
      _ = Module.finrank ℂ W * H₁.relIndex (J₁ ⊓ L) := by
          rw [mul_assoc, hdim, mul_comm]
  exact Nat.le_of_mul_le_mul_left key hpos

/-- For a Heisenberg pair on a finite-dimensional space and an Iwahori-type factorization
`J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` with `θ` trivial on `H₁ ∩ L` and on `H₁ ∩ U`, the indices
`[J₁ ∩ L : H₁ ∩ L]` and `[J₁ ∩ U : H₁ ∩ U]` agree. -/
theorem relIndex_lower_eq_upper (hη : IsHeisenbergPair H₁ J₁ η θ) {L M U : Subgroup G}
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) : H₁.relIndex (J₁ ⊓ L) = H₁.relIndex (J₁ ⊓ U) :=
  le_antisymm (hη.relIndex_upper_le_lower hI.symm hθU hθL)
    (hη.relIndex_upper_le_lower hI hθL hθU)

/-- **Irreducibility of the fixed vectors under the Levi part.** For a Heisenberg pair on a
finite-dimensional space and an Iwahori-type factorization `J₁ = (J₁ ∩ L)(J₁ ∩ M)(J₁ ∩ U)` with
`θ` trivial on `H₁ ∩ L` and `H₁ ∩ U`, every nonzero `J₁ ∩ M`-stable subspace of `η^{J₁ ∩ U}` is
all of `η^{J₁ ∩ U}`. -/
theorem eq_fixedSubspace_of_stable (hη : IsHeisenbergPair H₁ J₁ η θ) {L M U : Subgroup G}
    (hI : IsIwahoriFactorization J₁ L M U) (hθL : ∀ h : H₁, (h : G) ∈ L → θ h = 1)
    (hθU : ∀ h : H₁, (h : G) ∈ U → θ h = 1) (Z : Submodule ℂ W) (hZ : Z ≤ fixedSubspace η U)
    (hZM : ∀ m : J₁, (m : G) ∈ M → ∀ z ∈ Z, η m z ∈ Z) (hne : Z ≠ ⊥) :
    Z = fixedSubspace η U := by
  have := hη.irreducible
  have hspan := span_translates_eq_top η hI.decomp Z hZ hZM hne
  have hle := finrank_le_relIndex_mul_of_span η Z hspan
    (fun h hH hL z _ => hη.apply_eq_self hθL h hH hL z) (hη.relIndex_ne_zero L hθL)
  have hdim := hη.finrank_fixedSubspace_mul U hθU
  rw [← hη.relIndex_lower_eq_upper hI hθL hθU] at hdim
  have hpos : 0 < H₁.relIndex (J₁ ⊓ L) := Nat.pos_of_ne_zero (hη.relIndex_ne_zero L hθL)
  refine Submodule.eq_of_le_of_finrank_le hZ ?_
  have key : H₁.relIndex (J₁ ⊓ L) * Module.finrank ℂ (fixedSubspace η U) ≤
      H₁.relIndex (J₁ ⊓ L) * Module.finrank ℂ Z := by
    rw [mul_comm, hdim]
    exact hle
  exact Nat.le_of_mul_le_mul_left key hpos

section Projection

variable (hη : IsHeisenbergPair H₁ J₁ η θ) (K : Subgroup G)
  (hθK : ∀ h : H₁, (h : G) ∈ K → θ h = 1)

include hη

omit [FiniteDimensional ℂ W] in
private theorem normal_aux : ((H₁.subgroupOf J₁).subgroupOf (K.subgroupOf J₁)).Normal :=
  hη.normal.subgroupOf _

include hθK in
private theorem finiteIndex_aux :
    ((H₁.subgroupOf J₁).subgroupOf (K.subgroupOf J₁)).FiniteIndex :=
  ⟨by rw [relIndex_subgroupOf_eq]; exact hη.relIndex_ne_zero K hθK⟩

omit [FiniteDimensional ℂ W] in
include hθK in
private theorem trivial_aux :
    ∀ g ∈ (H₁.subgroupOf J₁).subgroupOf (K.subgroupOf J₁), η.comp (K.subgroupOf J₁).subtype g = 1 :=
  fun g hg => LinearMap.ext fun w => hη.apply_eq_self hθK (g : J₁) hg g.property w

/-- For a Heisenberg pair on a finite-dimensional space and a subgroup `K` with `θ` trivial on
`H₁ ∩ K` (`hθK`): the projection of `W` onto `η^{J₁ ∩ K}` obtained by averaging `η` over
`(J₁ ∩ K)/(H₁ ∩ K)`. -/
def fixedProjection : W →ₗ[ℂ] W :=
  haveI := hη.normal_aux K
  haveI := hη.finiteIndex_aux K hθK
  quotientAverage (η.comp (K.subgroupOf J₁).subtype)
    ((H₁.subgroupOf J₁).subgroupOf (K.subgroupOf J₁)) (hη.trivial_aux K hθK)

omit hη [FiniteDimensional ℂ W] in
private theorem invariants_eq_fixedSubspace :
    Representation.invariants (η.comp (K.subgroupOf J₁).subtype) = fixedSubspace η K := by
  ext w
  rw [Representation.mem_invariants, mem_fixedSubspace]
  exact ⟨fun hw j hj => hw ⟨j, hj⟩, fun hw b => hw b b.property⟩

theorem fixedProjection_mem (w : W) : hη.fixedProjection K hθK w ∈ fixedSubspace η K := by
  have := hη.normal_aux K
  have := hη.finiteIndex_aux K hθK
  rw [← invariants_eq_fixedSubspace K]
  exact quotientAverage_mem _ _ (hη.trivial_aux K hθK) w

theorem fixedProjection_eq_self {w : W} (hw : w ∈ fixedSubspace η K) :
    hη.fixedProjection K hθK w = w := by
  have := hη.normal_aux K
  have := hη.finiteIndex_aux K hθK
  rw [← invariants_eq_fixedSubspace K] at hw
  exact quotientAverage_eq_self _ _ (hη.trivial_aux K hθK) hw

/-- A linear map `A` with `A ∘ η(k) = A` for every `k ∈ J₁ ∩ K` satisfies `A ∘ π = A`. -/
theorem comp_fixedProjection {W' : Type*} [AddCommGroup W'] [Module ℂ W'] (A : W →ₗ[ℂ] W')
    (hA : ∀ k : J₁, (k : G) ∈ K → A ∘ₗ η k = A) : A ∘ₗ hη.fixedProjection K hθK = A := by
  have := hη.normal_aux K
  have := hη.finiteIndex_aux K hθK
  exact comp_quotientAverage _ _ (hη.trivial_aux K hθK) A (fun g => hA (g : J₁) g.property)

theorem fixedProjection_comp (k : J₁) (hk : (k : G) ∈ K) :
    hη.fixedProjection K hθK ∘ₗ η k = hη.fixedProjection K hθK := by
  have := hη.normal_aux K
  have := hη.finiteIndex_aux K hθK
  exact quotientAverage_comp _ _ (hη.trivial_aux K hθK) ⟨k, hk⟩

theorem fixedProjection_ne_zero : hη.fixedProjection K hθK ≠ 0 := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hη.fixedSubspace_ne_bot K hθK)
  intro h0
  apply hw0
  rw [← hη.fixedProjection_eq_self K hθK hw, h0, LinearMap.zero_apply]

end Projection

end IsHeisenbergPair

end Heisenberg

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
