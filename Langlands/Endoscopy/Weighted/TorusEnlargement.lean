import Langlands.Endoscopy.Principal.TorusComplex

/-! # Adjoining root coordinates to the torus complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal

variable {Γ U V : Type*} [Group Γ] [CommGroup U] [CommGroup V]

/-- Add one auxiliary group in both degrees with the identity as
its differential. The two actions have opposite triangular forms. -/
structure TorusEnlargement (C : TorusComplex Γ U V) (A : Type*) [CommGroup A] where
  act : Γ →* MulAut A
  left : Γ → A →* U
  right : Γ → V →* A
  left_one : ∀ a, left 1 a = 1
  right_one : ∀ v, right 1 v = 1
  left_mul : ∀ σ τ a, left (σ * τ) a = C.act₀ σ (left τ a) * left σ (act τ a)
  right_mul : ∀ σ τ v, right (σ * τ) v = act σ (right τ v) * right σ (C.act₁ τ v)
  killed : ∀ σ a, C.d (left σ a) = 1
  kills : ∀ σ u, right σ (C.d u) = 1
  regular : (Γ → U × A) → Prop
  reg : ∀ f, C.regular f → regular (fun σ => (f σ, 1))

namespace TorusEnlargement
variable {A : Type*} [CommGroup A] {C : TorusComplex Γ U V} (E : TorusEnlargement C A)

private def action {B : Type*} [CommGroup B] (f : Γ → B → B)
    (ho : ∀ b, f 1 b = b) (hm : ∀ σ τ b, f (σ * τ) b = f σ (f τ b))
    (hp : ∀ σ b c, f σ (b * c) = f σ b * f σ c) : Γ →* MulAut B where
  toFun σ :=
    { toFun := f σ
      invFun := f σ⁻¹
      left_inv b := by rw [← hm, inv_mul_cancel, ho]
      right_inv b := by rw [← hm, mul_inv_cancel, ho]
      map_mul' := hp σ }
  map_one' := MulEquiv.ext ho
  map_mul' σ τ := MulEquiv.ext (hm σ τ)

def act₀ : Γ →* MulAut (U × A) :=
  action (fun σ b => (C.act₀ σ b.1 * E.left σ b.2, E.act σ b.2))
    (by intro b; simp [E.left_one])
    (by intro σ τ b; simp [E.left_mul, mul_assoc])
    (by intro σ b c; simp; ac_rfl)

def act₁ : Γ →* MulAut (V × A) :=
  action (fun σ b => (C.act₁ σ b.1, E.act σ b.2 * E.right σ b.1))
    (by intro b; simp [E.right_one])
    (by intro σ τ b; simp [E.right_mul, mul_assoc])
    (by intro σ b c; simp; ac_rfl)

@[simp] theorem act₀_apply (σ : Γ) (b : U × A) :
    E.act₀ σ b = (C.act₀ σ b.1 * E.left σ b.2, E.act σ b.2) := rfl

@[simp] theorem act₁_apply (σ : Γ) (b : V × A) :
    E.act₁ σ b = (C.act₁ σ b.1, E.act σ b.2 * E.right σ b.1) := rfl

/-- The complex in which the auxiliary coordinate is present only at the point. -/
def point : TorusComplex Γ U (V × A) where
  act₀ := C.act₀
  act₁ := E.act₁
  d := C.d.prod 1
  equivariant σ u := by simp [C.equivariant, E.kills]
  regular := C.regular

/-- The complex in which the auxiliary coordinate occurs only in the cochain. -/
def cochain : TorusComplex Γ (U × A) V where
  act₀ := E.act₀
  act₁ := C.act₁
  d := C.d.comp (MonoidHom.fst U A)
  equivariant σ u := by simp [E.killed, C.equivariant]
  regular := E.regular

def full : TorusComplex Γ (U × A) (V × A) where
  act₀ := E.act₀
  act₁ := E.act₁
  d := C.d.prodMap (MonoidHom.id A)
  equivariant σ u := by
    change (C.d (C.act₀ σ u.1 * E.left σ u.2), E.act σ u.2) =
      (C.act₁ σ (C.d u.1), E.act σ u.2 * E.right σ (C.d u.1))
    rw [map_mul, C.equivariant, E.killed, E.kills, mul_one, mul_one]
  regular := E.regular

def forgetPoint : E.point.Map C where
  f₀ := MonoidHom.id U
  f₁ := MonoidHom.fst V A
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h := h

def dropPoint : E.full.Map E.cochain where
  f₀ := MonoidHom.id _
  f₁ := MonoidHom.fst V A
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h := h

def includeCochain : C.Map E.cochain where
  f₀ := (MonoidHom.id U).prod 1
  f₁ := MonoidHom.id V
  eq₀ σ u := by simp [cochain]
  eq₁ _ _ := rfl
  comm _ := rfl
  regular := E.reg

def includeFull : E.point.Map E.full where
  f₀ := (MonoidHom.id U).prod 1
  f₁ := MonoidHom.id _
  eq₀ σ u := by simp [point, full]
  eq₁ _ _ := rfl
  comm _ := rfl
  regular := E.reg

variable {x : (Γ → U) × V}

def liftPoint (x : (Γ → U) × V) (a : A) : (Γ → U) × (V × A) := (x.1, x.2, a)

theorem liftPoint_cycle (hx : C.IsCycle x) (a : A)
    (ha : ∀ σ, E.act σ a * E.right σ x.2 = a) :
    E.point.IsCycle (liftPoint x a) := by
  refine ⟨hx.1, hx.2.1, fun σ => ?_⟩
  apply Prod.ext
  · exact hx.2.2 σ
  · change 1 = a⁻¹ * (E.act σ a * E.right σ x.2)
    rw [ha, inv_mul_cancel]

/-- Remove the extra point coordinate by a boundary. -/
def reduce (x : (Γ → U) × V) (a : A) : (Γ → U × A) × (V × A) :=
  (fun σ => (x.1 σ / E.left σ a, a / E.act σ a), x.2, 1)

theorem reduce_eq (x : (Γ → U) × V) (a : A) :
    E.reduce x a = E.includeFull.push (liftPoint x a) * E.full.boundary (1, a⁻¹) := by
  ext σ <;> simp [reduce, includeFull, liftPoint, TorusComplex.Map.push,
    TorusComplex.boundary, full, div_eq_mul_inv]

theorem reduce_cycle (hx : C.IsCycle x) (a : A)
    (ha : ∀ σ, E.act σ a * E.right σ x.2 = a)
    (hr : E.regular (E.reduce x a).1) : E.full.IsCycle (E.reduce x a) := by
  refine ⟨hr, fun σ τ => ?_, fun σ => ?_⟩
  · simp [reduce, full, hx.2.1, E.left_mul, div_eq_mul_inv]
    simp [mul_comm, mul_left_comm, mul_assoc]
  · simp [reduce, full, E.killed, hx.2.2, (eq_div_iff_mul_eq').mpr (ha σ)]

/-- On the dual side divide out the parameter of the root characters. -/
def remove (x : (Γ → U) × V) (u : Γ → U × A) : (Γ → U × A) × (V × A) :=
  ((E.includeCochain.push x).1 / u, x.2, 1)

theorem remove_eq (x : (Γ → U) × V) (u : Γ → U × A) :
    (u, (1 : V)) * E.dropPoint.push (E.remove x u) = E.includeCochain.push x := by
  change (u * ((E.includeCochain.push x).1 / u), 1 * x.2) = _
  rw [mul_div_cancel, one_mul]
  rfl

theorem remove_cycle (hx : C.IsCycle x) (u : Γ → U × A) (hu : E.cochain.IsCycle (u, 1))
    (hs : ∀ σ, (u σ).2⁻¹ = E.right σ x.2)
    (hr : E.regular (E.remove x u).1) : E.full.IsCycle (E.remove x u) := by
  have hi := E.includeCochain.cycle hx
  refine ⟨hr, fun σ τ => ?_, fun σ => ?_⟩
  · change (E.includeCochain.push x).1 (σ * τ) / u (σ * τ) =
      ((E.includeCochain.push x).1 σ / u σ) * E.cochain.act₀ σ ((E.includeCochain.push x).1 τ / u τ)
    rw [hi.2.1, show u (σ * τ) = _ from hu.2.1 σ τ, map_div, mul_div_mul_comm]
  · have he : C.d (u σ).1 = 1 := by
      simpa [cochain] using hu.2.2 σ
    change (C.d (x.1 σ / (u σ).1), 1 / (u σ).2) =
      (x.2⁻¹ * C.act₁ σ x.2, (1 : A)⁻¹ * (E.act σ 1 * E.right σ x.2))
    simp [hx.2.2, he, hs]

variable {W U' V' A' : Type*} [Group W] [CommGroup U'] [CommGroup V'] [CommGroup A']
  {D : TorusComplex W U' V'} (H : TorusEnlargement D A')
  (Q : C.Pairing D) (P : E.point.Pairing H.cochain) (B : E.full.Pairing H.full)

/-- Two applications of naturality compare the initial and enlarged pairings. -/
theorem pair (hp : TorusComplex.Natural E.forgetPoint H.includeCochain P Q)
    (hb : TorusComplex.Natural E.includeFull H.dropPoint P B)
    {y : (W → U') × V'} (hx : C.IsCycle x) (hy : D.IsCycle y)
    (a : A) (ha : ∀ σ, E.act σ a * E.right σ x.2 = a)
    (hr : E.regular (E.reduce x a).1) (u : W → U' × A') (hu : H.cochain.IsCycle (u, 1))
    (hs : ∀ w, (u w).2⁻¹ = H.right w y.2) (ht : H.regular (H.remove y u).1) :
    Q.pair x y = P.pair (liftPoint x a) (u, 1) * B.pair (E.reduce x a) (H.remove y u) := by
  have h₁ := E.liftPoint_cycle hx a ha
  have h₂ := H.remove_cycle hy u hu hs ht
  have h₃ := E.reduce_cycle hx a ha hr
  have h₄ := H.includeCochain.cycle hy
  rw [← H.remove_eq y u] at h₄
  have he : E.forgetPoint.push (liftPoint x a) = x := rfl
  have hn := hp _ _ h₁ hy
  rw [he] at hn
  rw [← hn, ← H.remove_eq y u, P.mul_right _ _ _ h₁ hu
    (H.dropPoint.cycle h₂) h₄, hb _ _ h₁ h₂]
  rw [E.reduce_eq] at h₃ ⊢
  rw [B.change_left _ _ _ (E.includeFull.cycle h₁) h₂ h₃]

end TorusEnlargement
end Langlands.Endoscopy.Weighted
