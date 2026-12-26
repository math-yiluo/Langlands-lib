import Langlands.Endoscopy.Weighted.DiagramWeylCorrection
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The group-theoretic core of compatible Galois transport -/

namespace Langlands.Endoscopy.Weighted

section Core

variable {G H C T U Γ : Type*} [Group G] [Group H] [Group C] [CommGroup T] [CommGroup U]
  [Group Γ]

/-- The fixed-group Weyl elements are closed under composition. -/
theorem diagramFixedWeyl_mul_mem {R : Subgroup C} {v : C →* G} {i : T →* G}
    {w₁ w₂ : MulAut T} (h₁ : w₁ ∈ diagramFixedWeyl R v i)
    (h₂ : w₂ ∈ diagramFixedWeyl R v i) : w₁ * w₂ ∈ diagramFixedWeyl R v i := by
  obtain ⟨n₁, hn₁, e₁⟩ := h₁
  obtain ⟨n₂, hn₂, e₂⟩ := h₂
  refine ⟨n₁ * n₂, ?_, fun x => ?_⟩
  · have hc : (MulAut.conj (n₁ * n₂)).toMonoidHom =
        (MulAut.conj n₁).toMonoidHom.comp (MulAut.conj n₂).toMonoidHom := by
      ext y; simp [MulAut.conj_apply, mul_assoc]
    rw [hc, ← Subgroup.map_map, hn₂, hn₁]
  · rw [MulAut.mul_apply, e₁, e₂, map_mul]
    simp [MulAut.conj_apply, mul_assoc]

/-- The fixed-group Weyl elements are closed under inversion. -/
theorem diagramFixedWeyl_inv_mem {R : Subgroup C} {v : C →* G} {i : T →* G}
    {w : MulAut T} (h : w ∈ diagramFixedWeyl R v i) : w⁻¹ ∈ diagramFixedWeyl R v i := by
  obtain ⟨n, hn, e⟩ := h
  refine ⟨n⁻¹, ?_, fun x => ?_⟩
  · calc R.map (MulAut.conj n⁻¹).toMonoidHom
        = (R.map (MulAut.conj n).toMonoidHom).map (MulAut.conj n⁻¹).toMonoidHom := by
          rw [hn]
      _ = R := by
        rw [Subgroup.map_map]
        convert Subgroup.map_id R
        ext y; simp [MulAut.conj_apply, mul_assoc]
  · have e' := e (w⁻¹ x)
    rw [MulAut.apply_inv_self, MulAut.conj_apply] at e'
    rw [map_inv, MulAut.conj_apply, e']
    group

/-- A fixed-group Weyl element fixes a torus point with central image. -/
theorem diagramFixedWeyl_apply_of_mem_center {R : Subgroup C} {v : C →* G} {i : T →* G}
    (hi : Function.Injective i) {w : MulAut T} (hw : w ∈ diagramFixedWeyl R v i) {t : T}
    (ht : i t ∈ Subgroup.center G) : w t = t := by
  obtain ⟨n, -, e⟩ := hw
  apply hi
  rw [e, MulAut.conj_apply, Subgroup.mem_center_iff.mp ht (v n), mul_inv_cancel_right]

/-- Two fixed-group Weyl elements sending one point into the quotient class of
a central translate of a regular point agree. -/
theorem diagramFixedWeyl_eq_of_quotient {R : Subgroup C} {v : C →* G} {i : T →* G}
    {q : T →* U} (hi : Function.Injective i)
    (hfibre : ∀ w ∈ diagramFixedWeyl R v i, ∀ x y, q x = q y → q (w x) = q (w y))
    {a t s : T} (huniq : ∀ w ∈ diagramFixedWeyl R v i, q (w a) = q a → w = 1)
    (ht : i t ∈ Subgroup.center G) {w₁ w₂ : MulAut T} (h₁ : w₁ ∈ diagramFixedWeyl R v i)
    (h₂ : w₂ ∈ diagramFixedWeyl R v i) (e₁ : q (w₁ s) = q (t * a))
    (e₂ : q (w₂ s) = q (t * a)) : w₁ = w₂ := by
  have hu : w₂ * w₁⁻¹ ∈ diagramFixedWeyl R v i :=
    diagramFixedWeyl_mul_mem h₂ (diagramFixedWeyl_inv_mem h₁)
  have hs : (w₂ * w₁⁻¹) (w₁ s) = w₂ s := by
    rw [MulAut.mul_apply, MulAut.inv_apply_self]
  have h3 := hfibre _ hu _ _ e₁
  rw [hs, e₂, map_mul (w₂ * w₁⁻¹) t a, diagramFixedWeyl_apply_of_mem_center hi hu ht,
    map_mul q t, map_mul q t] at h3
  have h4 := huniq _ hu (mul_left_cancel h3).symm
  calc w₁ = w₂ * w₁⁻¹ * w₁ := by rw [h4, one_mul]
    _ = w₂ := inv_mul_cancel_right _ _

section Twisted

variable {X : Type*} (B : TwistedSpace G X)

/-- Left translation of a twisted space is injective. -/
theorem matchingCore_left_injective (c : G) : Function.Injective (B.left c) := by
  intro x y hxy
  have h := congrArg (B.left c⁻¹) hxy
  rwa [← B.mul_left, ← B.mul_left, inv_mul_cancel, B.one_left, B.one_left] at h

/-- Conjugation commutes with left translation by a central element. -/
theorem matchingCore_conj_left {c : G} (hc : c ∈ Subgroup.center G) (y : G) (p : X) :
    B.conj y (B.left c p) = B.left c (B.conj y p) := by
  unfold TwistedSpace.conj
  rw [← B.mul_left, Subgroup.mem_center_iff.mp hc y⁻¹, B.mul_left, B.commute]

/-- Left translation by a central element does not change the centralizer. -/
theorem matchingCore_centralizer_left {c : G} (hc : c ∈ Subgroup.center G) (p : X) :
    B.centralizer (B.left c p) = B.centralizer p := by
  ext y
  change B.conj y (B.left c p) = B.left c p ↔ B.conj y p = p
  rw [matchingCore_conj_left B hc]
  exact (matchingCore_left_injective B c).eq_iff

/-- Commutativity of a centralizer is invariant under conjugation of the point. -/
theorem matchingCore_isMulCommutative_of_conj {g : G} {p : X}
    (h : IsMulCommutative (B.centralizer (B.conj g p))) :
    IsMulCommutative (B.centralizer p) := by
  have mem : ∀ x ∈ B.centralizer p, g⁻¹ * x * g ∈ B.centralizer (B.conj g p) := by
    intro x hx
    change B.conj _ (B.conj g p) = B.conj g p
    rw [← B.conj_mul, show g * (g⁻¹ * x * g) = x * g by group, B.conj_mul]
    rw [show B.conj x p = p from hx]
  refine ⟨⟨fun x y => Subtype.ext ?_⟩⟩
  have key := congrArg Subtype.val
    (@Std.Commutative.comm _ _ h.is_comm ⟨_, mem x x.2⟩ ⟨_, mem y y.2⟩)
  change (g⁻¹ * x * g) * (g⁻¹ * y * g) = (g⁻¹ * y * g) * (g⁻¹ * x * g) at key
  change (x : G) * y = y * x
  calc (x : G) * y = g * ((g⁻¹ * x * g) * (g⁻¹ * y * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * y * g) * (g⁻¹ * x * g)) * g⁻¹ := by rw [key]
    _ = y * x := by group

end Twisted

section Action

variable [MulDistribMulAction Γ G]

/-- The transported action `y ↦ g σ(g)⁻¹ σ(y) (g σ(g)⁻¹)⁻¹` is an action. -/
theorem matchingCore_transport_mul (g y : G) (σ τ : Γ) :
    MulAut.conj (g * ((σ * τ) • g)⁻¹) ((σ * τ) • y) =
      MulAut.conj (g * (σ • g)⁻¹) (σ • MulAut.conj (g * (τ • g)⁻¹) (τ • y)) := by
  simp only [MulAut.conj_apply, mul_smul, smul_mul', smul_inv', mul_inv_rev, inv_inv]
  group

/-- `σ ↦ g σ(g)⁻¹` is a cocycle. -/
theorem matchingCore_cocycle (g : G) (σ τ : Γ) :
    g * ((σ * τ) • g)⁻¹ = g * (σ • g)⁻¹ * σ • (g * (τ • g)⁻¹) := by
  rw [smul_mul', smul_inv', mul_smul]; group

/-- Conjugation by a Galois translate. -/
theorem matchingCore_conj_smul (σ : Γ) (y x : G) :
    MulAut.conj (σ • y) x = σ • MulAut.conj y (σ⁻¹ • x) := by
  simp only [MulAut.conj_apply, smul_mul', smul_inv', smul_inv_smul]

/-- Each Galois element acts injectively. -/
theorem matchingCore_smul_injective (σ : Γ) : Function.Injective fun x : G => σ • x :=
  MulAction.injective σ

end Action

/-- A conjugation which, after a Galois twist, moves a regular endoscopic torus
point to a central translate normalizes the image of the torus. -/
theorem matchingCore_normalizes [MulDistribMulAction Γ H] [MulDistribMulAction Γ U]
    {j : U →* H} (hj : ∀ (σ : Γ) x, σ • j x = j (σ • x)) {y : H} {σ : Γ} {α c : U}
    (hc : j c ∈ Subgroup.center H)
    (hZ : Subgroup.centralizer ({j α} : Set H) ≤ j.range)
    (e : MulAut.conj y (σ • j α) = j c * j α) :
    j.range.map (MulAut.conj y).toMonoidHom = j.range := by
  have hcomm : ∀ x : H, (MulAut.conj y (σ • x)) * j α = j α * MulAut.conj y (σ • x) ↔
      x * j α = j α * x := by
    intro x
    have hcz := Subgroup.mem_center_iff.mp hc
    constructor
    · intro hx
      have h1 : MulAut.conj y (σ • x) * MulAut.conj y (σ • j α) =
          MulAut.conj y (σ • j α) * MulAut.conj y (σ • x) := by
        rw [e, ← mul_assoc, hcz, mul_assoc, hx, ← mul_assoc, ← hcz, mul_assoc]
      rw [← map_mul, ← map_mul, ← smul_mul', ← smul_mul'] at h1
      exact matchingCore_smul_injective σ ((MulAut.conj y).injective h1)
    · intro hx
      have h1 : MulAut.conj y (σ • x) * MulAut.conj y (σ • j α) =
          MulAut.conj y (σ • j α) * MulAut.conj y (σ • x) := by
        rw [← map_mul, ← map_mul, ← smul_mul', ← smul_mul', hx]
      rw [e, ← mul_assoc, hcz, mul_assoc, mul_assoc] at h1
      exact mul_left_cancel h1
  have hmem : ∀ x : H, x * j α = j α * x → x ∈ j.range := fun x hx =>
    hZ (Subgroup.mem_centralizer_iff.mpr fun k hk => by
      rw [Set.mem_singleton_iff.mp hk]; exact hx.symm)
  apply le_antisymm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    have hu : (MulAut.conj y).toMonoidHom (j u) = MulAut.conj y (σ • j (σ⁻¹ • u)) := by
      rw [hj, smul_inv_smul]; rfl
    rw [hu]
    apply hmem
    rw [hcomm, ← map_mul, ← map_mul, mul_comm]
  · rintro _ ⟨u, rfl⟩
    refine ⟨(MulAut.conj y)⁻¹ (j u), ?_, ?_⟩
    swap
    · change MulAut.conj y ((MulAut.conj y)⁻¹ (j u)) = j u
      exact MulAut.apply_inv_self H (MulAut.conj y) (j u)
    set x₀ := (MulAut.conj y)⁻¹ (j u)
    have hx₁ : σ⁻¹ • x₀ ∈ j.range := by
      apply hmem
      rw [← hcomm, smul_inv_smul, MulAut.apply_inv_self, ← map_mul, ← map_mul, mul_comm]
    obtain ⟨u₁, hu₁⟩ := hx₁
    refine ⟨σ • u₁, ?_⟩
    rw [← hj, hu₁, smul_inv_smul]

/-- The rationality of the chart coordinate of `δ = g⁻¹ (i a) δ₀ g` makes
`g σ(g)⁻¹` a transporter from the central translate `z_σ a` to `σ a`. -/
theorem matchingCore_conj_rational {X : Type*} [MulDistribMulAction Γ G]
    [MulDistribMulAction Γ T] (i : T →* G) (B : TwistedSpace G X) (δ₀ : X) (z : Γ → T)
    (hi : ∀ (σ : Γ) x, σ • i x = i (σ • x))
    (hθ : ∀ (σ : Γ) x, σ • B.ad δ₀ x = B.ad δ₀ (σ • x))
    (hzG : ∀ σ, i (z σ) ∈ Subgroup.center G) (δ : X)
    (hrat : ∀ σ : Γ, σ • (B.chart δ₀).symm δ = i (z σ) * (B.chart δ₀).symm δ)
    (a : T) (g : G) (hδ : δ = B.conj g (B.left (i a) δ₀)) (σ : Γ) :
    B.conj (g * (σ • g)⁻¹) (B.left (i (z σ * a)) δ₀) = B.left (i (σ • a)) δ₀ := by
  have hx : (B.chart δ₀).symm δ = g⁻¹ * i a * B.ad δ₀ g := by
    rw [hδ, Equiv.symm_apply_eq]
    exact (B.conj_chart_eq_iff δ₀ (i a) _ g).mpr rfl
  have e := hrat σ
  rw [hx] at e
  simp only [smul_mul', smul_inv', hi, hθ] at e
  have e' : i (σ • a) = (σ • g) * (i (z σ) * (g⁻¹ * i a * B.ad δ₀ g)) *
      (B.ad δ₀ (σ • g))⁻¹ := by
    rw [← e]; group
  change B.conj _ (B.chart δ₀ _) = B.chart δ₀ _
  rw [B.conj_chart_eq_iff, e', map_mul, map_mul, map_inv]
  have hc := Subgroup.mem_center_iff.mp (hzG σ) g⁻¹
  calc (g * (σ • g)⁻¹)⁻¹ * (i (z σ) * i a) * (B.ad δ₀ g * (B.ad δ₀ (σ • g))⁻¹)
      = (σ • g) * (g⁻¹ * i (z σ)) * i a * B.ad δ₀ g * (B.ad δ₀ (σ • g))⁻¹ := by group
    _ = (σ • g) * (i (z σ) * g⁻¹) * i a * B.ad δ₀ g * (B.ad δ₀ (σ • g))⁻¹ := by rw [hc]
    _ = _ := by group

/-- The endoscopic rationality of `γ = h⁻¹ j(q a) h` makes `h σ(h)⁻¹` move
`σ j(q a)` to the central translate `j(q(z_σ a))`. -/
theorem matchingCore_conj_rationalH [MulDistribMulAction Γ H] (j : U →* H) (q : T →* U)
    (z : Γ → T) (hzH : ∀ σ, j (q (z σ)) ∈ Subgroup.center H) (gamma : H)
    (hratH : ∀ σ : Γ, σ • gamma = j (q (z σ)) * gamma) (a : T) (h : H)
    (hgamma : gamma = MulAut.conj h⁻¹ (j (q a))) (σ : Γ) :
    MulAut.conj (h * (σ • h)⁻¹) (σ • j (q a)) = j (q (z σ)) * j (q a) := by
  have e := hratH σ
  rw [hgamma] at e
  simp only [MulAut.conj_apply, smul_mul', smul_inv', inv_inv] at e
  have e' : σ • j (q a) = (σ • h) * (j (q (z σ)) * (h⁻¹ * j (q a) * h)) * (σ • h)⁻¹ := by
    rw [← e]; group
  rw [MulAut.conj_apply, e']
  have hc := Subgroup.mem_center_iff.mp (hzH σ) h
  calc h * (σ • h)⁻¹ * ((σ • h) * (j (q (z σ)) * (h⁻¹ * j (q a) * h)) * (σ • h)⁻¹) *
        (h * (σ • h)⁻¹)⁻¹ = h * j (q (z σ)) * h⁻¹ * j (q a) := by group
    _ = j (q (z σ)) * h * h⁻¹ * j (q a) := by rw [hc]
    _ = _ := by group

/-- The centralizer of the regular endoscopic point is the endoscopic torus. -/
theorem matchingCore_centralizer_le (j : U →* H) (q : T →* U)
    (hjc : Subgroup.centralizer (j.range : Set H) ≤ j.range) (gamma : H)
    (hcommH : IsMulCommutative (Subgroup.centralizer ({gamma} : Set H))) (a : T) (h : H)
    (hgamma : gamma = MulAut.conj h⁻¹ (j (q a))) :
    Subgroup.centralizer ({j (q a)} : Set H) ≤ j.range := by
  have mem : ∀ y : H, y * j (q a) = j (q a) * y →
      h⁻¹ * y * h ∈ Subgroup.centralizer ({gamma} : Set H) := by
    intro y hy
    rw [Subgroup.mem_centralizer_iff]
    intro k hk
    rw [Set.mem_singleton_iff.mp hk, hgamma, MulAut.conj_apply, inv_inv]
    calc h⁻¹ * j (q a) * h * (h⁻¹ * y * h) = h⁻¹ * (j (q a) * y) * h := by group
      _ = h⁻¹ * (y * j (q a)) * h := by rw [hy]
      _ = _ := by group
  intro y hy
  have hy' : y * j (q a) = j (q a) * y :=
    ((Subgroup.mem_centralizer_iff.mp hy) _ (Set.mem_singleton _)).symm
  apply hjc
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨u, rfl⟩
  have hu : j u * j (q a) = j (q a) * j u := by rw [← map_mul, ← map_mul, mul_comm]
  have key := congrArg Subtype.val
    (@Std.Commutative.comm _ _ hcommH.is_comm ⟨_, mem _ hu⟩ ⟨_, mem _ hy'⟩)
  change (h⁻¹ * j u * h) * (h⁻¹ * y * h) = (h⁻¹ * y * h) * (h⁻¹ * j u * h) at key
  calc j u * y = h * ((h⁻¹ * j u * h) * (h⁻¹ * y * h)) * h⁻¹ := by group
    _ = h * ((h⁻¹ * y * h) * (h⁻¹ * j u * h)) * h⁻¹ := by rw [key]
    _ = y * j u := by group

/-- Compatible transport in the abstract setting. -/
theorem matchingTransport_core {X : Type*} [TopologicalSpace Γ]
    [MulDistribMulAction Γ G] [MulDistribMulAction Γ H] [MulDistribMulAction Γ C]
    [MulDistribMulAction Γ T] [MulDistribMulAction Γ U]
    (v : C →* G) (i : T →* G) (j : U →* H) (q : T →* U) (R : Subgroup C)
    (B : TwistedSpace G X) (δ₀ : X) (I : Subgroup Γ) (φ : Γ) (z : Γ → T)
    (hv : ∀ (σ : Γ) x, σ • v x = v (σ • x))
    (hi : ∀ (σ : Γ) x, σ • i x = i (σ • x))
    (hj : ∀ (σ : Γ) x, σ • j x = j (σ • x))
    (hθ : ∀ (σ : Γ) x, σ • B.ad δ₀ x = B.ad δ₀ (σ • x))
    (hθv : ∀ x, B.ad δ₀ (v x) = v x)
    (hiinj : Function.Injective i) (hjinj : Function.Injective j)
    (hjc : Subgroup.centralizer (j.range : Set H) ≤ j.range)
    (hlocG : ∀ x : G, IsLocallyConstant fun σ : Γ => σ • x)
    (hlocH : ∀ x : H, IsLocallyConstant fun σ : Γ => σ • x)
    (hdense : ∀ S : Subgroup Γ, IsClosed (S : Set Γ) → I ≤ S → φ ∈ S → S = ⊤)
    (hinertia : ∀ τ ∈ I, ∀ x, τ • q x = q (τ • x))
    (hweyl : DiagramWeylComparison φ R v i j q)
    (hcomap : i.range.comap v = R)
    (hfibre : ∀ w ∈ diagramFixedWeyl R v i, ∀ x y, q x = q y → q (w x) = q (w y))
    (hRW : ∀ b, IsMulCommutative (B.centralizer (B.left (i b) δ₀)) →
      B.centralizer (B.left (i b) δ₀) ≤ i.range ∧
      (∀ g b', B.conj g (B.left (i b) δ₀) = B.left (i b') δ₀ →
        ∃ w ∈ diagramFixedWeyl R v i, (∀ x, i (w x) = MulAut.conj g (i x)) ∧
          q (w b') = q b) ∧
      ∀ w ∈ diagramFixedWeyl R v i, q (w b) = q b → w = 1)
    (hreal : ∀ n : Γ → C, IsLocallyConstant n →
      (∀ σ, R.map (MulAut.conj (n σ)).toMonoidHom = R) →
      (∀ σ τ, (n (σ * τ))⁻¹ * (n σ * (σ • n τ)) ∈ R) →
      ∃ c : C, ∀ σ, (n σ)⁻¹ * (c * (σ • c)⁻¹) ∈ R)
    (hzG : ∀ σ, i (z σ) ∈ Subgroup.center G)
    (hzH : ∀ σ, j (q (z σ)) ∈ Subgroup.center H)
    (gamma : H) (δ : X)
    (hratH : ∀ σ : Γ, σ • gamma = j (q (z σ)) * gamma)
    (hrat : ∀ σ : Γ, σ • (B.chart δ₀).symm δ = i (z σ) * (B.chart δ₀).symm δ)
    (hcommH : IsMulCommutative (Subgroup.centralizer ({gamma} : Set H)))
    (hcommG : IsMulCommutative (B.centralizer δ))
    (a : T) (g : G) (h : H)
    (hδ : δ = B.conj g (B.left (i a) δ₀))
    (hgamma : gamma = MulAut.conj h⁻¹ (j (q a))) :
    ∃ c : C, ∀ σ : Γ, ∃ w : MulAut T,
      (∀ x, i (w x) = MulAut.conj (g * (σ • g)⁻¹) (i x)) ∧
      (∀ x, i (w x) = MulAut.conj (v c * (σ • v c)⁻¹) (i x)) ∧
      (∀ x, j (q (w (σ • x))) = MulAut.conj (h * (σ • h)⁻¹) (σ • j (q x))) := by
  classical
  -- commutativity of the centralizers of the regular twisted points
  have hcomm0 : IsMulCommutative (B.centralizer (B.left (i a) δ₀)) := by
    rw [hδ] at hcommG
    exact matchingCore_isMulCommutative_of_conj B hcommG
  have hcommσ : ∀ σ, IsMulCommutative (B.centralizer (B.left (i (z σ * a)) δ₀)) := by
    intro σ
    rw [map_mul, B.mul_left, matchingCore_centralizer_left B (hzG σ)]
    exact hcomm0
  obtain ⟨hcent0, -, huniq⟩ := hRW a hcomm0
  -- the fixed-group Weyl elements of the transporters `g σ(g)⁻¹`
  have hstep : ∀ σ : Γ, ∃ w ∈ diagramFixedWeyl R v i,
      (∀ x, i (w x) = MulAut.conj (g * (σ • g)⁻¹) (i x)) ∧
        q (w (σ • a)) = q (z σ * a) :=
    fun σ => (hRW (z σ * a) (hcommσ σ)).2.1 _ _
      (matchingCore_conj_rational i B δ₀ z hi hθ hzG δ hrat a g hδ σ)
  choose w hwW hw hwq using hstep
  have hw1 : ∀ x, w 1 x = x := fun x => hiinj (by
    rw [hw, one_smul, mul_inv_cancel, map_one, MulAut.one_apply])
  have hwmul : ∀ σ τ x, w (σ * τ) ((σ * τ) • x) = w σ (σ • w τ (τ • x)) := by
    intro σ τ x
    apply hiinj
    rw [hw (σ * τ), ← hi (σ * τ) x, matchingCore_transport_mul, hi τ x, ← hw τ,
      hi σ, ← hw σ]
  -- normalizers in the cover realizing these Weyl elements, locally constant in `σ`
  let Q : G → C → Prop := fun y n => R.map (MulAut.conj n).toMonoidHom = R ∧
    ∀ x, MulAut.conj (v n) (i x) = MulAut.conj y (i x)
  let N : G → C := fun y => Classical.epsilon (Q y)
  have hN : ∀ y, (∃ n, Q y n) → Q y (N y) := fun y hy => Classical.epsilon_spec hy
  let n : Γ → C := fun σ => N (g * (σ • g)⁻¹)
  have hnQ : ∀ σ, Q (g * (σ • g)⁻¹) (n σ) := fun σ => hN _ (by
    obtain ⟨n₀, hn₀, e₀⟩ := hwW σ
    exact ⟨n₀, hn₀, fun x => by rw [← e₀ x, hw σ x]⟩)
  have hn : ∀ σ x, MulAut.conj (v (n σ)) (i x) = i (w σ x) := fun σ x => by
    rw [(hnQ σ).2, hw]
  have hnloc : IsLocallyConstant n :=
    ((hlocG g).comp fun y => g * y⁻¹).comp N
  -- the cocycle law modulo the torus of the cover
  have hcoc : ∀ σ τ, (n (σ * τ))⁻¹ * (n σ * (σ • n τ)) ∈ R := by
    intro σ τ
    have ha : ∀ x, MulAut.conj (σ • v (n τ)) (i x) = i (σ • w τ (σ⁻¹ • x)) := fun x => by
      rw [matchingCore_conj_smul, hi σ⁻¹ x, hn, hi]
    have hb : ∀ x, MulAut.conj (σ • (g * (τ • g)⁻¹)) (i x) = i (σ • w τ (σ⁻¹ • x)) :=
      fun x => by rw [matchingCore_conj_smul, hi σ⁻¹ x, ← hw, hi]
    have hab : ∀ x, MulAut.conj (v (n σ) * σ • v (n τ)) (i x) =
        MulAut.conj (v (n (σ * τ))) (i x) := fun x => by
      rw [map_mul MulAut.conj (v (n σ)) (σ • v (n τ)), MulAut.mul_apply, ha, hn, hn,
        hw (σ * τ), matchingCore_cocycle,
        map_mul MulAut.conj (g * (σ • g)⁻¹) (σ • (g * (τ • g)⁻¹)), MulAut.mul_apply, hb,
        ← hw σ]
    have he : ∀ x, MulAut.conj (v ((n (σ * τ))⁻¹ * (n σ * (σ • n τ)))) (i x) = i x :=
      fun x => by
        rw [map_mul v (n (σ * τ))⁻¹ (n σ * (σ • n τ)), map_inv v, map_mul v (n σ),
          ← hv σ (n τ), map_mul MulAut.conj, MulAut.mul_apply, hab, map_inv MulAut.conj,
          MulAut.inv_apply_self]
    rw [← hcomap, Subgroup.mem_comap]
    apply hcent0
    change B.conj _ (B.chart δ₀ (i a)) = B.chart δ₀ (i a)
    rw [B.conj_chart_eq_iff, hθv]
    have e := he a
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at e
    rw [mul_assoc, ← e, inv_mul_cancel_left]
  -- realization of the cocycle by one transporter `c`
  obtain ⟨c, hc⟩ := hreal n hnloc (fun σ => (hnQ σ).1) hcoc
  have hc2 : ∀ σ x, i (w σ x) = MulAut.conj (v c * (σ • v c)⁻¹) (i x) := by
    intro σ x
    obtain ⟨t, ht⟩ := hweyl.torus ⟨_, hc σ, rfl⟩
    have hvc : v c * (σ • v c)⁻¹ = v (n σ) * i t := by
      rw [ht, ← map_mul, mul_inv_cancel_left, map_mul, map_inv, ← hv]
    have hti : MulAut.conj (i t) (i x) = i x := by
      rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul, mul_inv_cancel_comm]
    rw [hvc, map_mul MulAut.conj, MulAut.mul_apply, hti, hn]
  -- the endoscopic side
  have hZ := matchingCore_centralizer_le j q hjc gamma hcommH a h hgamma
  have hconjH := matchingCore_conj_rationalH j q z hzH gamma hratH a h hgamma
  have hnormH : ∀ σ : Γ, j.range.map (MulAut.conj (h * (σ • h)⁻¹)).toMonoidHom = j.range :=
    fun σ => matchingCore_normalizes hj (hzH σ) hZ (hconjH σ)
  let A : Γ → H → H := fun σ y => MulAut.conj (h * (σ • h)⁻¹) (σ • y)
  have hA1 : ∀ y, A 1 y = y := fun y => by
    simp only [A, one_smul, mul_inv_cancel, map_one, MulAut.one_apply]
  have hAmul : ∀ σ τ y, A (σ * τ) y = A σ (A τ y) := fun σ τ y =>
    matchingCore_transport_mul h y σ τ
  have hAinj : ∀ σ, Function.Injective (A σ) := fun σ =>
    (MulAut.conj (h * (σ • h)⁻¹)).injective.comp (MulAction.injective σ)
  let S : Subgroup Γ :=
    { carrier := {σ | ∀ x, j (q (w σ (σ • x))) = A σ (j (q x))}
      mul_mem' := by
        intro σ τ hσ hτ
        simp only [Set.mem_ofPred_eq] at hσ hτ ⊢
        intro x
        rw [hwmul, hσ, hτ, hAmul]
      one_mem' := by
        simp only [Set.mem_ofPred_eq]
        intro x
        rw [one_smul, hw1, hA1]
      inv_mem' := by
        intro σ hσ
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        intro x
        apply hAinj σ
        rw [← hσ, ← hwmul, ← hAmul, mul_inv_cancel, one_smul, hw1, hA1] }
  have hloc_w : ∀ x, IsLocallyConstant fun σ : Γ => w σ (σ • x) := fun x =>
    IsLocallyConstant.desc _ i (by
      have e : (i ∘ fun σ : Γ => w σ (σ • x)) = fun σ =>
          MulAut.conj (g * (σ • g)⁻¹) (σ • i x) := funext fun σ => by
        simp only [Function.comp_apply, hw, hi]
      rw [e]
      exact IsLocallyConstant.comp₂ (hlocG g) (hlocG (i x))
        fun a b => MulAut.conj (g * a⁻¹) b) hiinj
  have hSclosed : IsClosed (S : Set Γ) := by
    let _ : TopologicalSpace H := ⊥
    have _ : DiscreteTopology H := ⟨rfl⟩
    change IsClosed {σ : Γ | ∀ x, j (q (w σ (σ • x))) = A σ (j (q x))}
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_eq ?_ ?_
    · exact ((hloc_w x).comp fun t => j (q t)).continuous
    · exact (IsLocallyConstant.comp₂ (hlocH h) (hlocH (j (q x)))
        fun a b => MulAut.conj (h * a⁻¹) b).continuous
  -- elements whose endoscopic action is induced by a fixed-group Weyl element lie in `S`
  have hPof : ∀ σ (w' : MulAut T), w' ∈ diagramFixedWeyl R v i →
      (∀ x, A σ (j (q x)) = j (q (w' (σ • x)))) → σ ∈ S := by
    intro σ w' hw'W hw'
    have e₁ : q (w' (σ • a)) = q (z σ * a) := hjinj (by
      rw [← hw' a, map_mul q, map_mul j]
      exact hconjH σ)
    have hEq : w' = w σ :=
      diagramFixedWeyl_eq_of_quotient hiinj hfibre huniq (hzG σ) hw'W (hwW σ) e₁ (hwq σ)
    change ∀ x, j (q (w σ (σ • x))) = A σ (j (q x))
    intro x
    rw [← hEq]
    exact (hw' x).symm
  have hIS : I ≤ S := fun τ hτ => by
    obtain ⟨w', hw'W, hw'⟩ := hweyl.lift _ (hnormH τ)
    refine hPof τ w' hw'W fun x => ?_
    change MulAut.conj (h * (τ • h)⁻¹) (τ • j (q x)) = _
    rw [hj, hinertia τ hτ x, hw']
  have hφS : φ ∈ S := by
    obtain ⟨wF, hwFW, hwF⟩ := hweyl.frobenius
    obtain ⟨w', hw'W, hw'⟩ := hweyl.lift _ (hnormH φ)
    refine hPof φ (w' * wF) (diagramFixedWeyl_mul_mem hw'W hwFW) fun x => ?_
    change MulAut.conj (h * (φ • h)⁻¹) (φ • j (q x)) = _
    rw [hj, hwF x, hw', MulAut.mul_apply]
  refine ⟨c, fun σ => ⟨w σ, hw σ, hc2 σ, ?_⟩⟩
  have hσ : σ ∈ S := by
    rw [hdense S hSclosed hIS hφS]
    exact Subgroup.mem_top σ
  exact hσ

end Core

end Langlands.Endoscopy.Weighted
