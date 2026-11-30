import Langlands.Representation.Clifford.Coinduction

/-! # Mackey's irreducibility criterion for coinduction from a normal subgroup of finite index -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Representation Langlands.Clifford Langlands.Weil.InductionSemisimplicity

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

universe uG uV

variable {G : Type uG} [Group G] {H : Subgroup G} [H.Normal]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {θ : Representation ℂ H V}

/-- The cosets of `H` on which an equivariant function does not vanish. -/
def coindSupport (f : coindV H.subtype θ) : Set (G ⧸ H) :=
  (QuotientGroup.mk : G → G ⧸ H) '' {y | f.1 y ≠ 0}

omit [H.Normal] in
private theorem rep_injective (h : H) : Function.Injective (θ h) := by
  intro v w hvw
  have := congrArg (θ h⁻¹) hvw
  rwa [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at this

/-- Whether an equivariant function vanishes at a point depends only on the coset of `H`. -/
theorem coind_eq_zero_iff_of_mk_eq (f : coindV H.subtype θ) {y z : G}
    (hyz : (y : G ⧸ H) = z) : f.1 y = 0 ↔ f.1 z = 0 := by
  have h1 : y⁻¹ * z ∈ H := QuotientGroup.eq.mp hyz
  have h2 : z * y⁻¹ ∈ H := by
    have := Subgroup.Normal.conj_mem ‹H.Normal› _ h1 y
    simpa [mul_assoc] using this
  have hz : z = (⟨z * y⁻¹, h2⟩ : H) * y := by simp
  rw [hz]
  have hf := f.2 ⟨z * y⁻¹, h2⟩ y
  change f.1 ((⟨z * y⁻¹, h2⟩ : H) * y) = θ ⟨z * y⁻¹, h2⟩ (f.1 y) at hf
  rw [hf]
  exact ⟨fun h => by rw [h, map_zero], fun h => rep_injective _ (h.trans (map_zero _).symm)⟩

theorem mk_mem_coindSupport_iff (f : coindV H.subtype θ) (y : G) :
    (y : G ⧸ H) ∈ coindSupport f ↔ f.1 y ≠ 0 := by
  constructor
  · rintro ⟨z, hz, hzy⟩
    exact fun h => hz ((coind_eq_zero_iff_of_mk_eq f hzy).mpr h)
  · exact fun h => ⟨y, h, rfl⟩

/-- Translating by `x` does not enlarge the support. -/
theorem ncard_coindSupport_coind_le [H.FiniteIndex] (f : coindV H.subtype θ) (x : G) :
    (coindSupport (θ.coind H.subtype x f)).ncard ≤ (coindSupport f).ncard := by
  have hsub : coindSupport (θ.coind H.subtype x f) ⊆
      (fun q : G ⧸ H => q * ((x⁻¹ : G) : G ⧸ H)) '' coindSupport f := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨((y * x : G) : G ⧸ H), ⟨y * x, hy, rfl⟩, ?_⟩
    change (((y * x * x⁻¹ : G)) : G ⧸ H) = y
    rw [mul_inv_cancel_right]
  calc (coindSupport (θ.coind H.subtype x f)).ncard
      ≤ ((fun q : G ⧸ H => q * ((x⁻¹ : G) : G ⧸ H)) '' coindSupport f).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (coindSupport f).ncard := Set.ncard_image_le (Set.toFinite _)

/-- **Mackey's irreducibility criterion** for a normal subgroup `H` of finite index: if `θ` is
irreducible and no conjugate of `θ` by an element outside `H` has a nonzero intertwining map to
`θ`, the coinduction of `θ` to `G` is irreducible. No finite dimension is assumed. -/
theorem isIrreducible_coind_of_conjugatesDisjoint [H.FiniteIndex] [Nontrivial V]
    (hθ : θ.IsIrreducible) (hd : ConjugatesDisjoint H H le_rfl θ θ) :
    (θ.coind H.subtype).IsIrreducible := by
  classical
  have hbt : (⊥ : Subrepresentation (θ.coind H.subtype)) ≠ ⊤ := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hmem : extendByZero H θ v ∈ (⊤ : Subrepresentation (θ.coind H.subtype)).toSubmodule :=
      Submodule.mem_top
    rw [← h] at hmem
    exact hv (extendByZero_injective ((Submodule.mem_bot ℂ).mp hmem |>.trans (map_zero _).symm))
  have : Nontrivial (Subrepresentation (θ.coind H.subtype)) := ⟨⟨⊥, ⊤, hbt⟩⟩
  refine { eq_bot_or_eq_top := fun U => ?_ }
  by_cases hU : U = ⊥
  · exact Or.inl hU
  right
  obtain ⟨f₀, hf₀U, hf₀⟩ : ∃ f ∈ U.toSubmodule, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hU
    apply Subrepresentation.toSubmodule_injective
    exact (Submodule.eq_bot_iff _).mpr hcon
  obtain ⟨f₁, ⟨hf₁U, hf₁0⟩, hmin⟩ :=
    (measure fun f : coindV H.subtype θ => (coindSupport f).ncard).wf.has_min
      {f | f ∈ U.toSubmodule ∧ f ≠ 0} ⟨f₀, hf₀U, hf₀⟩
  obtain ⟨x, hx⟩ : ∃ x : G, f₁.1 x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf₁0 (Subtype.ext (funext hcon))
  set f := θ.coind H.subtype x f₁ with hfdef
  have hfU : f ∈ U.toSubmodule := U.apply_mem_toSubmodule x hf₁U
  have hf1 : f.1 1 ≠ 0 := by
    change f₁.1 (1 * x) ≠ 0
    rwa [one_mul]
  have hfmin : ∀ g ∈ U.toSubmodule, g ≠ 0 → (coindSupport f).ncard ≤ (coindSupport g).ncard :=
    fun g hg hg0 => (ncard_coindSupport_coind_le f₁ x).trans (not_lt.mp (hmin g ⟨hg, hg0⟩))
  -- elements of `U` supported in the support of `f` and vanishing at one are zero
  have hA : ∀ g ∈ U.toSubmodule, (∀ y, f.1 y = 0 → g.1 y = 0) → g.1 1 = 0 → g = 0 := by
    intro g hg hsupp hg1
    by_contra hg0
    have hsub : coindSupport g ⊆ coindSupport f := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, fun h => hy (hsupp y h), rfl⟩
    have hne : coindSupport g ≠ coindSupport f := by
      intro heq
      have h1 : ((1 : G) : G ⧸ H) ∈ coindSupport g := by
        rw [heq]
        exact (mk_mem_coindSupport_iff f 1).mpr hf1
      exact (mk_mem_coindSupport_iff g 1).mp h1 hg1
    have hlt := Set.ncard_lt_ncard (LE.le.ssubset_of_ne hsub hne) (Set.toFinite _)
    exact absurd (hfmin g hg hg0) (not_le.mpr hlt)
  -- the submodule of elements of `U` supported in the support of `f`
  let Z : Submodule ℂ (coindV H.subtype θ) :=
    { carrier := {g | g ∈ U.toSubmodule ∧ ∀ y, f.1 y = 0 → g.1 y = 0}
      add_mem' := fun {a b} ha hb => ⟨U.toSubmodule.add_mem ha.1 hb.1, fun y hy => by
        change a.1 y + b.1 y = 0
        rw [ha.2 y hy, hb.2 y hy, add_zero]⟩
      zero_mem' := ⟨U.toSubmodule.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun c a ha => ⟨U.toSubmodule.smul_mem c ha.1, fun y hy => by
        change c • a.1 y = 0
        rw [ha.2 y hy, smul_zero]⟩ }
  have hfZ : f ∈ Z := ⟨hfU, fun _ h => h⟩
  -- translation by an element of `H` preserves `Z`
  have hZH : ∀ (h : H) (g : coindV H.subtype θ), g ∈ Z → θ.coind H.subtype (h : G) g ∈ Z := by
    intro h g hg
    refine ⟨U.apply_mem_toSubmodule _ hg.1, fun y hy => ?_⟩
    change g.1 (y * h) = 0
    apply hg.2
    exact (coind_eq_zero_iff_of_mk_eq f (QuotientGroup.eq.mpr (by simp))).mp hy
  have hcoind1 : ∀ (h : H) (g : coindV H.subtype θ), (θ.coind H.subtype (h : G) g).1 1 =
      θ h (g.1 1) := by
    intro h g
    change g.1 (1 * h) = θ h (g.1 1)
    rw [one_mul]
    have := g.2 h 1
    simpa using this
  let ev : Z →ₗ[ℂ] V :=
    { toFun := fun g => (g : coindV H.subtype θ).1 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev_inj : Function.Injective ev := by
    intro a b hab
    have hsub := hA ((a : coindV H.subtype θ) - b) (U.toSubmodule.sub_mem a.2.1 b.2.1)
      (fun y hy => by
        change a.1.1 y - b.1.1 y = 0
        rw [a.2.2 y hy, b.2.2 y hy, sub_zero])
      (by change a.1.1 1 - b.1.1 1 = 0; exact sub_eq_zero.mpr hab)
    exact Subtype.ext (sub_eq_zero.mp hsub)
  have hev_surj : Function.Surjective ev := by
    let W : Subrepresentation θ := ⟨LinearMap.range ev, fun h v hv => by
      obtain ⟨g, rfl⟩ := hv
      exact ⟨⟨_, hZH h g g.2⟩, hcoind1 h g⟩⟩
    rcases hθ.eq_bot_or_eq_top W with hW | hW
    · exfalso
      have hmem : f.1 1 ∈ W.toSubmodule := ⟨⟨f, hfZ⟩, rfl⟩
      rw [hW] at hmem
      exact hf1 ((Submodule.mem_bot ℂ).mp hmem)
    · intro v
      have hmem : v ∈ W.toSubmodule := by rw [hW]; exact Submodule.mem_top
      exact hmem
  let e : Z ≃ₗ[ℂ] V := LinearEquiv.ofBijective ev ⟨hev_inj, hev_surj⟩
  -- `f` vanishes outside `H`
  have hout : ∀ q : G, q ∉ H → f.1 q = 0 := by
    intro q hq
    by_contra hfq
    let T₀ : V →ₗ[ℂ] V :=
      { toFun := fun v => ((e.symm v : Z) : coindV H.subtype θ).1 q
        map_add' := fun v w => by rw [map_add]; rfl
        map_smul' := fun c v => by rw [map_smul]; rfl }
    have hT : ∀ (n : H) (v : V),
        T₀ (θ (conjugateInclusion H H le_rfl q⁻¹ n) v) = θ (Subgroup.inclusion le_rfl n) (T₀ v) := by
      intro n v
      set g : Z := e.symm v with hg
      have hgv : (g : coindV H.subtype θ).1 1 = v := e.apply_symm_apply v
      set h : H := conjugateInclusion H H le_rfl q⁻¹ n
      have hsymm : e.symm (θ h v) = ⟨_, hZH h g g.2⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        change θ h v = (θ.coind H.subtype (h : G) (g : coindV H.subtype θ)).1 1
        rw [hcoind1, hgv]
      change ((e.symm (θ h v) : Z) : coindV H.subtype θ).1 q =
        θ (Subgroup.inclusion le_rfl n) (((e.symm v : Z) : coindV H.subtype θ).1 q)
      rw [hsymm, ← hg]
      change (g : coindV H.subtype θ).1 (q * h) = _
      have hqh : q * (h : G) = (Subgroup.inclusion le_rfl n : H) * q := by
        simp [h, conjugateInclusion, mul_assoc]
      rw [hqh]
      exact (g : coindV H.subtype θ).2 _ q
    let T : IntertwiningMap (θ.comp (conjugateInclusion H H le_rfl q⁻¹))
        (θ.comp (Subgroup.inclusion le_rfl)) :=
      T₀.intertwiningMap_of_isIntertwiningMap _ _ hT
    have hT0 := hd q⁻¹ (fun h => hq (by simpa using H.inv_mem h)) T
    have hval : T (f.1 1) = f.1 q := by
      have hsymm : e.symm (f.1 1) = ⟨f, hfZ⟩ := by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      change ((e.symm (f.1 1) : Z) : coindV H.subtype θ).1 q = f.1 q
      rw [hsymm]
    rw [hT0] at hval
    exact hfq hval.symm
  -- hence `f` is the extension by zero of its value at one
  have hfe : f = extendByZero H θ (f.1 1) := by
    apply Subtype.ext
    funext y
    by_cases hy : y ∈ H
    · rw [extendByZero_apply_of_mem _ hy]
      have := f.2 ⟨y, hy⟩ 1
      simpa using this
    · rw [extendByZero_apply_of_not_mem _ hy]
      exact hout y hy
  -- every extension by zero lies in `U`
  have hE : ∀ v, extendByZero H θ v ∈ U.toSubmodule := by
    let E : Subrepresentation θ :=
      ⟨{ carrier := {v | extendByZero H θ v ∈ U.toSubmodule}
         add_mem' := fun {a b} ha hb => by
           change extendByZero H θ (a + b) ∈ U.toSubmodule
           rw [map_add]
           exact U.toSubmodule.add_mem ha hb
         zero_mem' := by
           change extendByZero H θ 0 ∈ U.toSubmodule
           rw [map_zero]
           exact U.toSubmodule.zero_mem
         smul_mem' := fun c a ha => by
           change extendByZero H θ (c • a) ∈ U.toSubmodule
           rw [map_smul]
           exact U.toSubmodule.smul_mem c ha }, fun h v hv => by
        change extendByZero H θ (θ h v) ∈ U.toSubmodule
        rw [← coind_extendByZero]
        exact U.apply_mem_toSubmodule _ hv⟩
    rcases hθ.eq_bot_or_eq_top E with hE | hE
    · exfalso
      have hmem : f.1 1 ∈ E.toSubmodule := by
        change extendByZero H θ (f.1 1) ∈ U.toSubmodule
        rw [← hfe]
        exact hfU
      rw [hE] at hmem
      exact hf1 ((Submodule.mem_bot ℂ).mp hmem)
    · intro v
      have hmem : v ∈ E.toSubmodule := by rw [hE]; exact Submodule.mem_top
      exact hmem
  apply Subrepresentation.toSubmodule_injective
  apply Submodule.eq_top_iff'.mpr
  intro F
  rw [← sum_coind_extendByZero F]
  exact Submodule.sum_mem _ fun q _ => U.apply_mem_toSubmodule _ (hE _)

end Langlands.KazhdanPatterson
