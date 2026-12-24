import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Finiteness of nonabelian `H¹` of a compact group by dévissage -/

namespace Langlands.GroupTheory.ContinuousH1

universe u v

section Algebra

variable {Γ : Type u} [Group Γ] {H : Type v} [Group H]

/-- The cocycle identity `b(στ) = b(σ) · σ(b(τ))`. -/
def IsCocycle (act : Γ →* MulAut H) (b : Γ → H) : Prop :=
  ∀ σ τ, b (σ * τ) = b σ * act σ (b τ)

theorem act_inv_apply (act : Γ →* MulAut H) (σ : Γ) (x : H) : act σ⁻¹ (act σ x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

theorem act_apply_inv (act : Γ →* MulAut H) (σ : Γ) (x : H) : act σ (act σ⁻¹ x) = x := by
  rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]

theorem IsCocycle.apply_one {act : Γ →* MulAut H} {b : Γ → H} (hb : IsCocycle act b) :
    b 1 = 1 := by
  have h := hb 1 1
  rw [one_mul, act.map_one, MulAut.one_apply] at h
  exact (mul_eq_left.mp h.symm)

theorem IsCocycle.apply_inv {act : Γ →* MulAut H} {b : Γ → H} (hb : IsCocycle act b) (σ : Γ) :
    b σ⁻¹ = (act σ⁻¹ (b σ))⁻¹ := by
  have h := hb σ⁻¹ σ
  rw [inv_mul_cancel, hb.apply_one] at h
  exact eq_inv_of_mul_eq_one_left h.symm

/-- A cohomologous function `g b(σ) σ(g)⁻¹` is again a cocycle. -/
theorem IsCocycle.conj {act : Γ →* MulAut H} {b : Γ → H} (hb : IsCocycle act b) (g : H) :
    IsCocycle act fun σ => g * b σ * (act σ g)⁻¹ := by
  intro σ τ
  simp only [hb σ τ, map_mul, map_inv, MulAut.mul_apply]
  group

/-- The action on a stable subgroup. -/
def restrictAct (act : Γ →* MulAut H) (S : Subgroup H) (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S) :
    Γ →* MulAut S where
  toFun σ :=
    { toFun := fun x => ⟨act σ x, hS σ x x.2⟩
      invFun := fun x => ⟨act σ⁻¹ x, hS σ⁻¹ x x.2⟩
      left_inv := fun x => Subtype.ext (act_inv_apply act σ x)
      right_inv := fun x => Subtype.ext (act_apply_inv act σ x)
      map_mul' := fun x y => by
        ext
        simp }
  map_one' := by
    ext x
    simp
  map_mul' := fun σ τ => by
    ext x
    simp

@[simp] theorem restrictAct_apply (act : Γ →* MulAut H) (S : Subgroup H)
    (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S) (σ : Γ) (x : S) :
    ((restrictAct act S hS σ x : S) : H) = act σ x := rfl

theorem map_eq_of_stable (act : Γ →* MulAut H) (A : Subgroup H)
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) (σ : Γ) :
    A.map (act σ).toMonoidHom = A := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun x hx => hA σ x hx) fun x hx => ?_
  exact ⟨act σ⁻¹ x, hA _ _ hx, act_apply_inv act σ x⟩

/-- The action on the quotient by a stable normal subgroup. -/
def quotientAct (act : Γ →* MulAut H) (A : Subgroup H) [A.Normal]
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) : Γ →* MulAut (H ⧸ A) where
  toFun σ := QuotientGroup.congr A A (act σ) (map_eq_of_stable act A hA σ)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => change ((act 1 x : H) : H ⧸ A) = (x : H ⧸ A); simp
  map_mul' := fun σ τ => by
    ext x
    induction x using QuotientGroup.induction_on with
    | H x => change ((act (σ * τ) x : H) : H ⧸ A) = ((act σ (act τ x) : H) : H ⧸ A); simp

@[simp] theorem quotientAct_mk (act : Γ →* MulAut H) (A : Subgroup H) [A.Normal]
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) (σ : Γ) (x : H) :
    quotientAct act A hA σ (x : H ⧸ A) = ((act σ x : H) : H ⧸ A) := rfl

/-- The action twisted by a cocycle: `σ ⋆ x = b(σ) σ(x) b(σ)⁻¹`. -/
def twistAct (act : Γ →* MulAut H) (b : Γ → H) (hb : IsCocycle act b) : Γ →* MulAut H where
  toFun σ := MulAut.conj (b σ) * act σ
  map_one' := by
    rw [hb.apply_one, map_one, map_one, one_mul]
  map_mul' := fun σ τ => by
    ext x
    simp only [MulAut.mul_apply, MulAut.conj_apply, hb σ τ, act.map_mul, (act σ).map_mul,
      (act σ).map_inv]
    group

@[simp] theorem twistAct_apply (act : Γ →* MulAut H) (b : Γ → H) (hb : IsCocycle act b)
    (σ : Γ) (x : H) : twistAct act b hb σ x = b σ * act σ x * (b σ)⁻¹ := rfl

/-- A subgroup stable under the action and normalized by the values of `b` is stable under
the twisted action. -/
theorem twistAct_mem {act : Γ →* MulAut H} {b : Γ → H} (hb : IsCocycle act b)
    (A : Subgroup H) (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A)
    (hbA : ∀ σ, ∀ x ∈ A, b σ * x * (b σ)⁻¹ ∈ A) :
    ∀ σ, ∀ x ∈ A, twistAct act b hb σ x ∈ A := fun σ x hx => hbA σ _ (hA σ x hx)

end Algebra

section Topology

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {H : Type v} [Group H]

/-- Finitely many locally constant cocycles represent every class. -/
def HasFiniteH1 (act : Γ →* MulAut H) : Prop :=
  ∃ (n : ℕ) (r : Fin n → Γ → H), ∀ b : Γ → H, IsLocallyConstant b → IsCocycle act b →
    ∃ (i : Fin n) (g : H), ∀ σ, b σ = g⁻¹ * r i σ * act σ g

/-- Every orbit map is locally constant. -/
def IsSmooth (act : Γ →* MulAut H) : Prop :=
  ∀ g : H, IsLocallyConstant fun σ => act σ g

variable (Γ) in
/-- Every smooth action of `Γ` on a finite group of `Type v` has finitely many locally
constant cocycles. -/
def HasFiniteCocycles : Prop :=
  ∀ (W : Type v) [Group W] [Finite W] (act : Γ →* MulAut W), IsSmooth act →
    {b : Γ → W | IsLocallyConstant b ∧ IsCocycle act b}.Finite

/-- A family indexed by any finite type suffices. -/
theorem hasFiniteH1_of_finite_index {act : Γ →* MulAut H} (ι : Type*) [Finite ι]
    (r : ι → Γ → H)
    (h : ∀ b : Γ → H, IsLocallyConstant b → IsCocycle act b →
      ∃ (i : ι) (g : H), ∀ σ, b σ = g⁻¹ * r i σ * act σ g) :
    HasFiniteH1 act := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, fun i => r (e.symm i), fun b hb hc => ?_⟩
  obtain ⟨i, g, hg⟩ := h b hb hc
  exact ⟨e i, g, fun σ => by simpa using hg σ⟩

/-- Finitely many cocycles give finitely many classes. -/
theorem hasFiniteH1_of_finite_cocycles {act : Γ →* MulAut H}
    (h : {b : Γ → H | IsLocallyConstant b ∧ IsCocycle act b}.Finite) :
    HasFiniteH1 act := by
  have := h.to_subtype
  refine hasFiniteH1_of_finite_index _ (fun b : {b : Γ → H | IsLocallyConstant b ∧
    IsCocycle act b} => (b : Γ → H)) fun b hb hc => ⟨⟨b, hb, hc⟩, 1, fun σ => ?_⟩
  simp

/-- Finite coefficients. -/
theorem hasFiniteH1_of_finite (hFC : HasFiniteCocycles.{u, v} Γ) [Finite H]
    {act : Γ →* MulAut H} (hact : IsSmooth act) : HasFiniteH1 act :=
  hasFiniteH1_of_finite_cocycles (hFC H act hact)

/-- A cocycle all of whose values are trivial has only one class. -/
theorem hasFiniteH1_of_forall_coboundary {act : Γ →* MulAut H}
    (h : ∀ b : Γ → H, IsLocallyConstant b → IsCocycle act b →
      ∃ g : H, ∀ σ, b σ = g⁻¹ * act σ g) : HasFiniteH1 act := by
  refine hasFiniteH1_of_finite_index Unit (fun _ _ => 1) fun b hb hc => ?_
  obtain ⟨g, hg⟩ := h b hb hc
  exact ⟨(), g, fun σ => by simpa using hg σ⟩

theorem IsSmooth.restrict {act : Γ →* MulAut H} (h : IsSmooth act) (S : Subgroup H)
    (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S) : IsSmooth (restrictAct act S hS) := fun x =>
  IsLocallyConstant.desc _ Subtype.val (h x) Subtype.val_injective

theorem IsSmooth.quotient {act : Γ →* MulAut H} (h : IsSmooth act) (A : Subgroup H) [A.Normal]
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) : IsSmooth (quotientAct act A hA) := by
  intro x
  induction x using QuotientGroup.induction_on with
  | H x => exact (h x).comp _

theorem IsSmooth.twist {act : Γ →* MulAut H} (h : IsSmooth act) {b : Γ → H}
    (hb : IsCocycle act b) (hl : IsLocallyConstant b) : IsSmooth (twistAct act b hb) :=
  fun x => (hl.mul (h x)).mul hl.inv

theorem isLocallyConstant_conj {act : Γ →* MulAut H} (h : IsSmooth act) {b : Γ → H}
    (hl : IsLocallyConstant b) (g : H) : IsLocallyConstant fun σ => g * b σ * (act σ g)⁻¹ :=
  ((IsLocallyConstant.const g).mul hl).mul (h g).inv

/-- If every class meets a stable subgroup `S`, finiteness passes from `S` to `H`. -/
theorem hasFiniteH1_of_subgroup {act : Γ →* MulAut H} (hact : IsSmooth act)
    (S : Subgroup H) (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S)
    (hall : ∀ b : Γ → H, IsLocallyConstant b → IsCocycle act b →
      ∃ g : H, ∀ σ, g * b σ * (act σ g)⁻¹ ∈ S)
    (hfin : HasFiniteH1 (restrictAct act S hS)) : HasFiniteH1 act := by
  obtain ⟨n, r, hr⟩ := hfin
  refine ⟨n, fun i σ => (r i σ : H), fun b hb hc => ?_⟩
  obtain ⟨g, hg⟩ := hall b hb hc
  set b' : Γ → S := fun σ => ⟨g * b σ * (act σ g)⁻¹, hg σ⟩
  have hb' : IsLocallyConstant b' :=
    IsLocallyConstant.desc _ Subtype.val (isLocallyConstant_conj hact hb g) Subtype.val_injective
  have hc' : IsCocycle (restrictAct act S hS) b' := by
    intro σ τ
    exact Subtype.ext ((hc.conj g) σ τ)
  obtain ⟨i, s, hs⟩ := hr b' hb' hc'
  refine ⟨i, (s : H) * g, fun σ => ?_⟩
  have := congrArg Subtype.val (hs σ)
  simp only [b', Subgroup.coe_mul, Subgroup.coe_inv, restrictAct_apply] at this
  rw [map_mul]
  calc b σ = g⁻¹ * (g * b σ * (act σ g)⁻¹) * act σ g := by group
    _ = _ := by rw [this]; group

/-- Dévissage along a stable normal subgroup (Serre, *Galois cohomology*, I §5.5). -/
theorem hasFiniteH1_of_normal {act : Γ →* MulAut H} (hact : IsSmooth act)
    (A : Subgroup H) [A.Normal] (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A)
    (hQ : HasFiniteH1 (quotientAct act A hA))
    (hfib : ∀ (b : Γ → H) (hb : IsCocycle act b), IsLocallyConstant b →
      HasFiniteH1 (restrictAct (twistAct act b hb) A
        (twistAct_mem hb A hA fun σ x hx => ‹A.Normal›.conj_mem x hx (b σ)))) :
    HasFiniteH1 act := by
  classical
  obtain ⟨n, r, hr⟩ := hQ
  let P : Fin n → Prop := fun i => ∃ b : Γ → H, IsLocallyConstant b ∧ IsCocycle act b ∧
    ∀ σ, (b σ : H ⧸ A) = r i σ
  have key : ∀ i : {i // P i}, ∃ (bi : Γ → H) (hbi : IsCocycle act bi) (m : ℕ)
      (s : Fin m → Γ → A), IsLocallyConstant bi ∧ (∀ σ, (bi σ : H ⧸ A) = r i σ) ∧
      ∀ a : Γ → A, IsLocallyConstant a →
        IsCocycle (restrictAct (twistAct act bi hbi) A
          (twistAct_mem hbi A hA fun σ x hx => ‹A.Normal›.conj_mem x hx (bi σ))) a →
        ∃ (j : Fin m) (x : A), ∀ σ, a σ = x⁻¹ * s j σ *
          restrictAct (twistAct act bi hbi) A
            (twistAct_mem hbi A hA fun σ x hx => ‹A.Normal›.conj_mem x hx (bi σ)) σ x := by
    rintro ⟨i, bi, hl, hbi, hlift⟩
    obtain ⟨m, s, hs⟩ := hfib bi hbi hl
    exact ⟨bi, hbi, m, s, hl, hlift, hs⟩
  choose bi hbi m s hl hlift hs using key
  refine hasFiniteH1_of_finite_index (Σ i : {i // P i}, Fin (m i))
    (fun k σ => (s k.1 k.2 σ : H) * bi k.1 σ) fun b hb hc => ?_
  -- the image in the quotient
  have hqc : IsCocycle (quotientAct act A hA) fun σ => (b σ : H ⧸ A) := by
    intro σ τ
    simp [hc σ τ]
  obtain ⟨i, gbar, hgbar⟩ := hr (fun σ => (b σ : H ⧸ A)) (hb.comp _) hqc
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gbar
  set b' : Γ → H := fun σ => g * b σ * (act σ g)⁻¹ with hb'def
  have hb'l : IsLocallyConstant b' := isLocallyConstant_conj hact hb g
  have hb'c : IsCocycle act b' := hc.conj g
  have hb'q : ∀ σ, (b' σ : H ⧸ A) = r i σ := by
    intro σ
    have := hgbar σ
    simp only [quotientAct_mk] at this
    simp only [hb'def, QuotientGroup.mk_mul, QuotientGroup.mk_inv, this]
    group
  have hPi : P i := ⟨b', hb'l, hb'c, hb'q⟩
  set i' : {i // P i} := ⟨i, hPi⟩
  have hmem : ∀ σ, b' σ * (bi i' σ)⁻¹ ∈ A := by
    intro σ
    have : (b' σ : H ⧸ A) = (bi i' σ : H ⧸ A) := by rw [hb'q, hlift]
    rw [← div_eq_mul_inv]
    exact QuotientGroup.eq_iff_div_mem.mp this
  set a : Γ → A := fun σ => ⟨b' σ * (bi i' σ)⁻¹, hmem σ⟩
  have hal : IsLocallyConstant a :=
    IsLocallyConstant.desc _ Subtype.val (hb'l.mul (hl i').inv) Subtype.val_injective
  have hac : IsCocycle (restrictAct (twistAct act (bi i') (hbi i')) A
      (twistAct_mem (hbi i') A hA fun σ x hx => ‹A.Normal›.conj_mem x hx (bi i' σ))) a := by
    intro σ τ
    apply Subtype.ext
    simp only [a, Subgroup.coe_mul, restrictAct_apply, twistAct_apply, hb'c σ τ, hbi i' σ τ,
      map_mul, map_inv]
    group
  obtain ⟨j, x, hx⟩ := hs i' a hal hac
  refine ⟨⟨i', j⟩, (x : H) * g, fun σ => ?_⟩
  have h1 := congrArg Subtype.val (hx σ)
  simp only [a, Subgroup.coe_mul, Subgroup.coe_inv, restrictAct_apply, twistAct_apply] at h1
  have h2 : b' σ = (x : H)⁻¹ * s i' j σ * bi i' σ * act σ x := by
    calc b' σ = (b' σ * (bi i' σ)⁻¹) * bi i' σ := by group
      _ = _ := by rw [h1]; group
  calc b σ = g⁻¹ * b' σ * act σ g := by simp only [hb'def]; group
    _ = _ := by rw [h2, map_mul]; group

/-- Transport along an equivariant isomorphism. -/
theorem HasFiniteH1.of_mulEquiv {H' : Type*} [Group H'] {act : Γ →* MulAut H}
    {act' : Γ →* MulAut H'} (e : H ≃* H') (he : ∀ σ x, e (act σ x) = act' σ (e x))
    (h : HasFiniteH1 act) : HasFiniteH1 act' := by
  obtain ⟨n, r, hr⟩ := h
  refine ⟨n, fun i σ => e (r i σ), fun b hb hc => ?_⟩
  have hb' : IsLocallyConstant fun σ => e.symm (b σ) := hb.comp _
  have hc' : IsCocycle act fun σ => e.symm (b σ) := by
    intro σ τ
    apply e.injective
    simp only [map_mul, he, MulEquiv.apply_symm_apply, hc σ τ]
  obtain ⟨i, g, hg⟩ := hr _ hb' hc'
  refine ⟨i, e g, fun σ => ?_⟩
  have := congrArg e (hg σ)
  simpa [he] using this

omit [TopologicalSpace Γ] in
/-- A stable subgroup `A` gives a subgroup of `S` stable under the restricted action. -/
theorem subgroupOf_stable (act : Γ →* MulAut H) (S A : Subgroup H)
    (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S) (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) :
    ∀ σ, ∀ x ∈ A.subgroupOf S, restrictAct act S hS σ x ∈ A.subgroupOf S :=
  fun σ x hx => hA σ x hx

/-- Dévissage inside a stable subgroup `S` along a stable subgroup `A ≤ S` that is normal
in `S`. The fibres are the twists by `S`-valued cocycles. -/
theorem hasFiniteH1_restrict_of_normal {act : Γ →* MulAut H} (hact : IsSmooth act)
    (S A : Subgroup H) (hAS : A ≤ S) (hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S)
    (hA : ∀ σ, ∀ x ∈ A, act σ x ∈ A) [(A.subgroupOf S).Normal]
    (hQ : HasFiniteH1 (quotientAct (restrictAct act S hS) (A.subgroupOf S)
      (subgroupOf_stable act S A hS hA)))
    (hfib : ∀ (b : Γ → H) (hb : IsCocycle act b), IsLocallyConstant b → (∀ σ, b σ ∈ S) →
      ∀ hbA : (∀ σ, ∀ x ∈ A, twistAct act b hb σ x ∈ A),
        HasFiniteH1 (restrictAct (twistAct act b hb) A hbA)) :
    HasFiniteH1 (restrictAct act S hS) := by
  refine hasFiniteH1_of_normal (hact.restrict S hS) (A.subgroupOf S)
    (subgroupOf_stable act S A hS hA) hQ fun bS hbS hlS => ?_
  have hb : IsCocycle act fun σ => (bS σ : H) := fun σ τ => congrArg Subtype.val (hbS σ τ)
  have hl : IsLocallyConstant fun σ => (bS σ : H) := hlS.comp Subtype.val
  have hbA : ∀ σ, ∀ x ∈ A, twistAct act _ hb σ x ∈ A := fun σ x hx =>
    ‹(A.subgroupOf S).Normal›.conj_mem ⟨act σ x, hS σ x (hAS hx)⟩ (hA σ x hx) (bS σ)
  refine (hfib _ hb hl (fun σ => (bS σ).2) hbA).of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe hAS).symm fun σ x => ?_
  exact Subtype.ext (Subtype.ext rfl)

/-! ## Averaging over a finite quotient -/

omit [TopologicalSpace Γ] in
/-- If a cocycle with commutative values is trivial on `Δ` of finite index `d`, then
`a(σ)^d = P σ(P)⁻¹` for `P` the product of the values of `a` on `Γ ⧸ Δ`. -/
theorem exists_pow_eq_of_trivial_on {M : Type v} [CommGroup M] (act : Γ →* MulAut M)
    {a : Γ → M} (ha : IsCocycle act a) (Δ : Subgroup Γ) [Finite (Γ ⧸ Δ)]
    (htriv : ∀ δ ∈ Δ, a δ = 1) :
    ∃ P : M, ∀ σ, a σ ^ Nat.card (Γ ⧸ Δ) = P * (act σ P)⁻¹ := by
  classical
  have hright : ∀ σ δ, δ ∈ Δ → a (σ * δ) = a σ := fun σ δ hδ => by
    rw [ha, htriv δ hδ, map_one, mul_one]
  let abar : Γ ⧸ Δ → M := Quotient.lift a fun x y hxy => by
    have h := hright x (x⁻¹ * y) (QuotientGroup.leftRel_apply.mp hxy)
    rw [mul_inv_cancel_left] at h
    exact h.symm
  have habar : ∀ x : Γ, abar (x : Γ ⧸ Δ) = a x := fun x => rfl
  let _ := Fintype.ofFinite (Γ ⧸ Δ)
  refine ⟨∏ q, abar q, fun σ => ?_⟩
  have hsmul : ∀ q : Γ ⧸ Δ, abar (σ • q) = a σ * act σ (abar q) := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
      change abar ((σ * x : Γ) : Γ ⧸ Δ) = _
      rw [habar, habar, ha]
  have hprod : ∏ q, abar (σ • q) = ∏ q, abar q :=
    Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun q => rfl
  simp only [hsmul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← map_prod] at hprod
  rw [Nat.card_eq_fintype_card]
  exact eq_mul_inv_of_mul_eq hprod

/-- The subgroup where a cocycle is trivial. -/
def kernelSubgroup {act : Γ →* MulAut H} {a : Γ → H} (ha : IsCocycle act a) : Subgroup Γ where
  carrier := {σ | a σ = 1}
  one_mem' := ha.apply_one
  mul_mem' := fun {σ τ} hσ hτ => by
    change a (σ * τ) = 1
    change a σ = 1 at hσ
    change a τ = 1 at hτ
    rw [ha, hσ, hτ, map_one, one_mul]
  inv_mem' := fun {σ} hσ => by
    change a σ⁻¹ = 1
    change a σ = 1 at hσ
    rw [ha.apply_inv, hσ, map_one, inv_one]

omit [TopologicalSpace Γ] in
/-- The subgroup where a cocycle takes values in a stable subgroup `C`. -/
def valueSubgroup {act : Γ →* MulAut H} {b : Γ → H} (hb : IsCocycle act b) (C : Subgroup H)
    (hC : ∀ σ, ∀ x ∈ C, act σ x ∈ C) : Subgroup Γ where
  carrier := {σ | b σ ∈ C}
  one_mem' := by
    change b 1 ∈ C
    rw [hb.apply_one]
    exact C.one_mem
  mul_mem' := fun {σ τ} hσ hτ => by
    change b (σ * τ) ∈ C
    rw [hb σ τ]
    exact C.mul_mem hσ (hC σ _ hτ)
  inv_mem' := fun {σ} hσ => by
    change b σ⁻¹ ∈ C
    rw [hb.apply_inv]
    exact C.inv_mem (hC _ _ hσ)

/-! ## Uniquely divisible coefficients -/

/-- Every `n`-th power map with `n ≠ 0` is bijective. -/
def IsUniquelyDivisible (M : Type*) [Monoid M] : Prop :=
  ∀ n : ℕ, n ≠ 0 → Function.Bijective fun x : M => x ^ n

theorem IsUniquelyDivisible.of_mulEquiv {M M' : Type*} [Monoid M] [Monoid M'] (e : M ≃* M')
    (h : IsUniquelyDivisible M) : IsUniquelyDivisible M' := by
  intro n hn
  have hb := h n hn
  have : (fun x : M' => x ^ n) = e ∘ (fun x : M => x ^ n) ∘ e.symm := by
    funext x
    simp [map_pow]
  rw [this]
  exact e.bijective.comp (hb.comp e.symm.bijective)

/-- If `C = T·U` with `T ∩ U = 1` and `T` commuting with `C`, then `U ≅ C ⧸ T`. -/
noncomputable def complementMulEquiv (C T U : Subgroup H) (hUC : U ≤ C)
    [(T.subgroupOf C).Normal] (hCT : ∀ c ∈ C, ∀ t ∈ T, c * t = t * c)
    (hTU : ∀ c ∈ C, ∃ t ∈ T, ∃ u ∈ U, c = t * u) (hTUinf : ∀ x ∈ T, x ∈ U → x = 1) :
    U ≃* (C ⧸ T.subgroupOf C) :=
  MulEquiv.ofBijective ((QuotientGroup.mk' (T.subgroupOf C)).comp (Subgroup.inclusion hUC)) <| by
    refine ⟨(injective_iff_map_eq_one _).mpr fun u hu => ?_, fun q => ?_⟩
    · have hu' : ((Subgroup.inclusion hUC u : C) : C ⧸ T.subgroupOf C) = 1 := hu
      have hmem : Subgroup.inclusion hUC u ∈ T.subgroupOf C := (QuotientGroup.eq_one_iff _).mp hu'
      exact Subtype.ext (hTUinf u hmem u.2)
    · induction q using QuotientGroup.induction_on with
      | H c =>
        obtain ⟨t, ht, u, hu, hc⟩ := hTU c c.2
        refine ⟨⟨u, hu⟩, ?_⟩
        change ((Subgroup.inclusion hUC ⟨u, hu⟩ : C) : C ⧸ T.subgroupOf C) = c
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inclusion]
        rw [hc, ← hCT u (hUC hu) t ht, inv_mul_cancel_left]
        exact ht

variable [IsTopologicalGroup Γ] [CompactSpace Γ]

/-- Commutative uniquely divisible coefficients have trivial `H¹`. -/
theorem hasFiniteH1_of_comm_uniquelyDivisible {M : Type v} [Group M]
    (hcomm : ∀ x y : M, x * y = y * x) (hM : IsUniquelyDivisible M) (act : Γ →* MulAut M) :
    HasFiniteH1 act := by
  let _ : CommGroup M := { ‹Group M› with mul_comm := hcomm }
  refine hasFiniteH1_of_forall_coboundary fun a ha hc => ?_
  have hΔ : IsOpen ((kernelSubgroup hc : Subgroup Γ) : Set Γ) := ha.isOpen_fiber 1
  have := Subgroup.quotient_finite_of_isOpen _ hΔ
  obtain ⟨P, hP⟩ := exists_pow_eq_of_trivial_on act hc (kernelSubgroup hc) fun δ hδ => hδ
  have hn : Nat.card (Γ ⧸ kernelSubgroup hc) ≠ 0 := Nat.card_pos.ne'
  obtain ⟨Q, hQ⟩ := (hM _ hn).2 P
  simp only at hQ
  refine ⟨Q⁻¹, fun σ => ?_⟩
  have h1 : (Q⁻¹ * a σ * act σ Q) ^ Nat.card (Γ ⧸ kernelSubgroup hc) =
      1 ^ Nat.card (Γ ⧸ kernelSubgroup hc) := by
    rw [mul_pow, mul_pow, hP σ, inv_pow, hQ, ← map_pow, hQ, one_pow]
    group
  have h2 : Q⁻¹ * a σ * act σ Q = 1 := (hM _ hn).1 h1
  calc a σ = Q * (Q⁻¹ * a σ * act σ Q) * (act σ Q)⁻¹ := by group
    _ = _ := by rw [h2, map_inv]; group

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem center_stable {U : Type v} [Group U] (act : Γ →* MulAut U) :
    ∀ σ, ∀ x ∈ Subgroup.center U, act σ x ∈ Subgroup.center U := by
  intro σ x hx
  rw [Subgroup.mem_center_iff] at hx ⊢
  intro g
  calc g * act σ x = act σ (act σ⁻¹ g * x) := by rw [map_mul, act_apply_inv]
    _ = act σ (x * act σ⁻¹ g) := by rw [hx]
    _ = act σ x * g := by rw [map_mul, act_apply_inv]

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem IsUniquelyDivisible.center {U : Type v} [Group U] (hU : IsUniquelyDivisible U) :
    IsUniquelyDivisible (Subgroup.center U) := by
  intro n hn
  refine ⟨fun x y hxy => Subtype.ext ((hU n hn).1 (congrArg Subtype.val hxy)), fun z => ?_⟩
  obtain ⟨y, hy⟩ := (hU n hn).2 (z : U)
  replace hy : y ^ n = z := hy
  have hyc : y ∈ Subgroup.center U := by
    rw [Subgroup.mem_center_iff]
    intro g
    have h1 : (g * y * g⁻¹) ^ n = y ^ n := by
      rw [conj_pow, hy, Subgroup.mem_center_iff.mp z.2 g]
      group
    have h2 : g * y * g⁻¹ = y := (hU n hn).1 h1
    calc g * y = g * y * g⁻¹ * g := by group
      _ = y * g := by rw [h2]
  exact ⟨⟨y, hyc⟩, Subtype.ext hy⟩

omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] in
theorem IsUniquelyDivisible.quotient_center {U : Type v} [Group U]
    (hU : IsUniquelyDivisible U) : IsUniquelyDivisible (U ⧸ Subgroup.center U) := by
  intro n hn
  refine ⟨fun x y hxy => ?_, fun z => ?_⟩
  · induction x using QuotientGroup.induction_on with
    | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
    simp only [← QuotientGroup.mk_pow] at hxy
    have hz : (y ^ n)⁻¹ * x ^ n ∈ Subgroup.center U := QuotientGroup.eq.mp hxy.symm
    obtain ⟨⟨w, hw⟩, hwn⟩ := (hU.center n hn).2 ⟨_, hz⟩
    have hwn' : w ^ n = (y ^ n)⁻¹ * x ^ n := congrArg Subtype.val hwn
    have hcomm : Commute y w := by
      show y * w = w * y
      exact Subgroup.mem_center_iff.mp hw y
    have : x ^ n = (y * w) ^ n := by
      rw [hcomm.mul_pow, hwn']
      group
    have hx : x = y * w := (hU n hn).1 this
    rw [hx, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff w).mpr hw, mul_one]
  · induction z using QuotientGroup.induction_on with
    | H z =>
    obtain ⟨y, hy⟩ := (hU n hn).2 z
    have hy' : y ^ n = z := hy
    refine ⟨(y : U ⧸ Subgroup.center U), ?_⟩
    change (y : U ⧸ Subgroup.center U) ^ n = z
    rw [← QuotientGroup.mk_pow, hy']

/-- Uniquely divisible nilpotent coefficients have trivial `H¹`. -/
theorem hasFiniteH1_of_nilpotent (U : Type v) [Group U] [Group.IsNilpotent U]
    (hU : IsUniquelyDivisible U) (act : Γ →* MulAut U) (hact : IsSmooth act) :
    HasFiniteH1 act := by
  revert hU act
  refine Group.nilpotent_center_quotient_ind (P := fun U _ _ => IsUniquelyDivisible U →
    ∀ act : Γ →* MulAut U, IsSmooth act → HasFiniteH1 act) U ?_ ?_
  · intro U _ _ _ act _
    exact hasFiniteH1_of_forall_coboundary fun b _ _ => ⟨1, fun σ => Subsingleton.elim _ _⟩
  · intro U _ _ ih hU act hact
    refine hasFiniteH1_of_normal hact (Subgroup.center U) (center_stable act)
      (ih hU.quotient_center _ (hact.quotient _ _)) fun b hb _ => ?_
    exact hasFiniteH1_of_comm_uniquelyDivisible
      (fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.2 x)) hU.center _

/-! ## Torus-like coefficients -/

/-- Serre's argument for tori: commutative divisible coefficients with finite `n`-torsion,
whose cocycles become coboundaries on a fixed open subgroup. -/
theorem hasFiniteH1_of_torusLike (hFC : HasFiniteCocycles.{u, v} Γ) {M : Type v} [Group M]
    (hcomm : ∀ x y : M, x * y = y * x) {act : Γ →* MulAut M} (hact : IsSmooth act)
    (hdiv : ∀ n : ℕ, n ≠ 0 → ∀ m : M, ∃ m' : M, m' ^ n = m)
    (htors : ∀ n : ℕ, n ≠ 0 → {m : M | m ^ n = 1}.Finite)
    (h90 : ∃ Δ : Subgroup Γ, IsOpen (Δ : Set Γ) ∧ ∀ a : Γ → M, IsLocallyConstant a →
      IsCocycle act a → ∃ m : M, ∀ δ ∈ Δ, a δ = m⁻¹ * act δ m) :
    HasFiniteH1 act := by
  let _ : CommGroup M := { ‹Group M› with mul_comm := hcomm }
  obtain ⟨Δ, hΔ, h90⟩ := h90
  have := Subgroup.quotient_finite_of_isOpen Δ hΔ
  set n := Nat.card (Γ ⧸ Δ) with hndef
  have hn : n ≠ 0 := Nat.card_pos.ne'
  let S : Subgroup M :=
    { carrier := {m | m ^ n = 1}
      mul_mem' := fun {x y} hx hy => by
        change (x * y) ^ n = 1
        change x ^ n = 1 at hx
        change y ^ n = 1 at hy
        rw [mul_pow, hx, hy, one_mul]
      one_mem' := one_pow n
      inv_mem' := fun {x} hx => by
        change x⁻¹ ^ n = 1
        change x ^ n = 1 at hx
        rw [inv_pow, hx, inv_one] }
  have hS : ∀ σ, ∀ x ∈ S, act σ x ∈ S := fun σ x hx => by
    change (act σ x) ^ n = 1
    change x ^ n = 1 at hx
    rw [← map_pow, hx, map_one]
  have : Finite S := (htors n hn).to_subtype
  refine hasFiniteH1_of_subgroup hact S hS (fun a ha hc => ?_)
    (hasFiniteH1_of_finite hFC (hact.restrict S hS))
  obtain ⟨m, hm⟩ := h90 a ha hc
  have ha1 : IsCocycle act fun σ => m * a σ * (act σ m)⁻¹ := hc.conj m
  have htriv : ∀ δ ∈ Δ, m * a δ * (act δ m)⁻¹ = 1 := fun δ hδ => by
    rw [hm δ hδ]
    group
  obtain ⟨P, hP⟩ := exists_pow_eq_of_trivial_on act ha1 Δ htriv
  obtain ⟨Q, hQ⟩ := hdiv n hn P
  refine ⟨Q⁻¹ * m, fun σ => ?_⟩
  change (Q⁻¹ * m * a σ * (act σ (Q⁻¹ * m))⁻¹) ^ n = 1
  have e : Q⁻¹ * m * a σ * (act σ (Q⁻¹ * m))⁻¹ = Q⁻¹ * (m * a σ * (act σ m)⁻¹) * act σ Q := by
    rw [map_mul, map_inv]
    group
  rw [e, mul_pow, mul_pow, hP σ, inv_pow, hQ, ← map_pow, hQ]
  group

/-! ## The normalizer of a Cartan subgroup -/

/-- Abstract form of Serre's proof of finiteness of `H¹` over a local field
(*Galois cohomology*, III §4.3, Theorem 4): every class meets a stable subgroup `N`
containing a stable normal subgroup `C` of finite index, with `C = T·U`, `T ∩ U = 1`,
`T` central in `C` and normal in `N`, `U` nilpotent and uniquely divisible, `T` commutative,
divisible with finite `n`-torsion, and with trivial `H¹` (Hilbert 90) for the restrictions
of cocycles to open subgroups of some open subgroup `Δ₀`. -/
theorem hasFiniteH1_of_torusNormalizer (hFC : HasFiniteCocycles.{u, v} Γ)
    {act : Γ →* MulAut H} (hact : IsSmooth act) (N C T U : Subgroup H)
    (hN : ∀ σ, ∀ x ∈ N, act σ x ∈ N) (hC : ∀ σ, ∀ x ∈ C, act σ x ∈ C)
    (hT : ∀ σ, ∀ x ∈ T, act σ x ∈ T) (hCN : C ≤ N) (hTC : T ≤ C) (hUC : U ≤ C)
    (hCnorm : ∀ n ∈ N, ∀ c ∈ C, n * c * n⁻¹ ∈ C) (hTnorm : ∀ n ∈ N, ∀ t ∈ T, n * t * n⁻¹ ∈ T)
    (hCT : ∀ c ∈ C, ∀ t ∈ T, c * t = t * c) (hTU : ∀ c ∈ C, ∃ t ∈ T, ∃ u ∈ U, c = t * u)
    (hTUinf : ∀ x ∈ T, x ∈ U → x = 1) (hNC : Finite (N ⧸ C.subgroupOf N))
    (hUnil : Group.IsNilpotent U) (hUdiv : IsUniquelyDivisible U)
    (hTdiv : ∀ n : ℕ, n ≠ 0 → ∀ t ∈ T, ∃ s ∈ T, s ^ n = t)
    (hTtors : ∀ n : ℕ, n ≠ 0 → {t : H | t ∈ T ∧ t ^ n = 1}.Finite)
    (h90 : ∃ Δ₀ : Subgroup Γ, IsOpen (Δ₀ : Set Γ) ∧ ∀ Δ : Subgroup Γ, IsOpen (Δ : Set Γ) →
      Δ ≤ Δ₀ → ∀ a : Γ → H, IsLocallyConstant a → (∀ σ, a σ ∈ T) →
        (∀ δ ∈ Δ, ∀ ε ∈ Δ, a (δ * ε) = a δ * act δ (a ε)) →
        ∃ t ∈ T, ∀ δ ∈ Δ, a δ = t⁻¹ * act δ t)
    (hall : ∀ b : Γ → H, IsLocallyConstant b → IsCocycle act b →
      ∃ g : H, ∀ σ, g * b σ * (act σ g)⁻¹ ∈ N) :
    HasFiniteH1 act := by
  obtain ⟨Δ₀, hΔ₀, h90⟩ := h90
  refine hasFiniteH1_of_subgroup hact N hN hall ?_
  have hCnormal : (C.subgroupOf N).Normal := ⟨fun x hx g => hCnorm g g.2 x hx⟩
  refine hasFiniteH1_restrict_of_normal hact N C hCN hN hC
    (hasFiniteH1_of_finite hFC ((hact.restrict N hN).quotient _ _)) ?_
  -- the fibres over `N ⧸ C`: twists by `N`-valued cocycles `b`
  intro b hb hbl hbN hbC
  have hact1 : IsSmooth (twistAct act b hb) := hact.twist hb hbl
  have hT1 : ∀ σ, ∀ x ∈ T, twistAct act b hb σ x ∈ T := fun σ x hx =>
    hTnorm _ (hbN σ) _ (hT σ x hx)
  have hTnormal : (T.subgroupOf C).Normal := ⟨fun x hx g => hTnorm g (hCN g.2) x hx⟩
  let e := complementMulEquiv C T U hUC hCT hTU hTUinf
  have hQnil : Group.IsNilpotent (C ⧸ T.subgroupOf C) := Group.nilpotent_of_mulEquiv e
  refine hasFiniteH1_restrict_of_normal hact1 C T hTC hbC hT1
    (hasFiniteH1_of_nilpotent _ (hUdiv.of_mulEquiv e) _ ((hact1.restrict C hbC).quotient _ _)) ?_
  -- the fibres over `C ⧸ T`: twists by `C`-valued cocycles `b'`
  intro b' hb' hb'l hb'C hb'T
  have hact2 : IsSmooth (twistAct (twistAct act b hb) b' hb') := hact1.twist hb' hb'l
  let Δ : Subgroup Γ := Δ₀ ⊓ valueSubgroup hb C hC
  have hΔ : IsOpen (Δ : Set Γ) := hΔ₀.inter (hbl (C : Set H))
  have hkey : ∀ δ ∈ Δ, ∀ x ∈ T, twistAct (twistAct act b hb) b' hb' δ x = act δ x := by
    intro δ hδ x hx
    have hδC : b δ ∈ C := (Subgroup.mem_inf.mp hδ).2
    have h1 : b δ * act δ x * (b δ)⁻¹ = act δ x := by
      rw [hCT _ hδC _ (hT δ x hx), mul_inv_cancel_right]
    change b' δ * (b δ * act δ x * (b δ)⁻¹) * (b' δ)⁻¹ = act δ x
    rw [h1, hCT _ (hb'C δ) _ (hT δ x hx), mul_inv_cancel_right]
  refine hasFiniteH1_of_torusLike hFC (M := T)
    (fun x y => Subtype.ext (hCT x (hTC x.2) y y.2)) (hact2.restrict T hb'T) ?_ ?_
    ⟨Δ, hΔ, fun a ha hc => ?_⟩
  · intro n hn m
    obtain ⟨s, hs, hsn⟩ := hTdiv n hn m m.2
    exact ⟨⟨s, hs⟩, Subtype.ext (by simpa using hsn)⟩
  · intro n hn
    refine ((hTtors n hn).preimage fun _ _ _ _ h => Subtype.val_injective h).subset ?_
    intro m hm
    exact ⟨m.2, by simpa using congrArg Subtype.val (show m ^ n = 1 from hm)⟩
  · obtain ⟨t, ht, htt⟩ := h90 Δ hΔ inf_le_left (fun σ => (a σ : H)) (ha.comp _)
      (fun σ => (a σ).2) fun δ hδ ε _ => by
        have := congrArg Subtype.val (hc δ ε)
        simp only [Subgroup.coe_mul, restrictAct_apply] at this
        rw [this, hkey δ hδ _ (a ε).2]
    refine ⟨⟨t, ht⟩, fun δ hδ => Subtype.ext ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, restrictAct_apply]
    rw [hkey δ hδ t ht]
    exact htt δ hδ

end Topology

end Langlands.GroupTheory.ContinuousH1
