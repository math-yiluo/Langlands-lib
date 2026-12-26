import Langlands.Stabilization.Descent.DescentEdges

/-! # Restriction to inertia and the covering torus of MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter

/-- Comparison at one inertia group `I`. The inertia action on the covering
torus `A` can be nontrivial even when the centre is unramified. -/
structure InertiaDiagram {W : Type} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} (R : DescentChart L)
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover L A C)
    {I : Type} [Group I] (f : I →* W) where
  k : A →* R.T
  projection : ∀ a, R.j (k a) = P.π (P.j a)
  onto : ∀ x, ∃ a, R.p (k a) = R.p x
  twist : ∀ a, k (P.τ a) = R.θ (k a)
  fixedTorus : ∀ a, P.τ a = a → R.q (k a) = 1
  unramified : ∀ w z, R.p z = 1 → R.σ (f w) z = z
  ρ : I →* MulAut A
  equivariant : ∀ w a, k (ρ w a) = R.σ (f w) (k a)
  commute : ∀ w a, P.τ (ρ w a) = ρ w (P.τ a)
  n : I → C
  image : ∀ w, P.π (n w) = R.r (f w)
  fixed : ∀ w, P.θ (n w) = n w
  action : ∀ w a, P.j (ρ w a) = n w * P.j a * (n w)⁻¹

namespace InertiaDiagram

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {R : DescentChart L} {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C]
  {P : InertiaCover L A C} {I : Type} [Group I] {f : I →* W} (D : InertiaDiagram R P f)

/-- The image of the covering torus differential. -/
def differences (P : InertiaCover L A C) : Subgroup A :=
  (MonoidHom.mk' (fun a => a * (P.τ a)⁻¹)
    (by intros; simp [mul_assoc, mul_comm, mul_left_comm])).range

/-- Preimage of the inertia-fixed subgroup of the quotient. -/
def eligible : Subgroup A where
  carrier := {a | ∀ w, D.ρ w a * a⁻¹ ∈ differences P}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb w
    rw [map_mul, mul_inv_rev, show D.ρ w a * D.ρ w b * (b⁻¹ * a⁻¹) =
      D.ρ w a * a⁻¹ * (D.ρ w b * b⁻¹) by ac_rfl]
    exact (differences P).mul_mem (ha w) (hb w)
  inv_mem' := by
    intro a ha w
    rw [map_inv, inv_inv, mul_comm]
    simpa only [mul_inv_rev, inv_inv] using (differences P).inv_mem (ha w)

/-- Fixed cosets in the quotient of the covering torus by `1 − τ`. -/
abbrev FixedClasses := D.eligible ⧸ (differences P).comap D.eligible.subtype

/-- Restriction of both entries of an ambient cochain pair. -/
def restrictPair (R : DescentChart L) (f : I →* W) :
    ((W → R.A) × R.B) →* ((I → R.A) × R.B) where
  toFun x := (x.1 ∘ f, x.2)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Ambient quotient at inertia, with the restricted total boundary. -/
abbrev LocalClasses (R : DescentChart L) (f : I →* W) :=
  ((I → R.A) × R.B) ⧸ ((restrictPair R f).comp R.change).range

/-- Project a pair on the covering torus and pass to its ambient local class. -/
def localPair (v : I → A) (a : A) : LocalClasses R f :=
  QuotientGroup.mk' _ (R.q ∘ D.k ∘ v, R.p (D.k a))

end InertiaDiagram

open InertiaDiagram

/-- Restriction, the map from fixed cosets and its image test, including the
pointwise input of the unramifiedness argument. -/
def DescentRestrictionStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (R : DescentChart L) [IsTopologicalGroup R.A]
    {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover L A C)
    {I : Type} [Group I] (f : I →* W) (D : InertiaDiagram R P f),
    ∃ (res : R.Parameters →* LocalClasses R f) (φ : D.FixedClasses →* LocalClasses R f),
      (∀ x : R.liftedCycles, res (R.parameter x) =
        QuotientGroup.mk' _ (restrictPair R f (R.project x.val))) ∧
      (∀ (a : D.eligible) (v : I → A), (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a.val * a.val⁻¹) →
        φ a = D.localPair v a.val) ∧
      ∀ x : R.liftedCycles,
        (res (R.parameter x) ∈ φ.range ↔ ∃ (a : A) (v : I → A),
          (∀ w, v w * (P.τ (v w))⁻¹ = D.ρ w a * a⁻¹) ∧ R.p x.val.2 = R.p (D.k a) ∧
          ∀ w, R.q (x.val.1 (f w)) = R.q (D.k (v w))) ∧
        (res (R.parameter x) ∈ φ.range → ∀ w, Nonempty (InertiaLift P R.j.range
          (R.j x.val.2) (R.j (x.val.1 (f w))) (R.r (f w))))

end Langlands.Stabilization.Descent
