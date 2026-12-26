import Langlands.Stabilization.Descent.DescentRealization

/-! # The parameter group and its edge maps in MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L)

/-- Project both lifted coordinates. -/
def project : ((W → R.T) × R.T) →* ((W → R.A) × R.B) where
  toFun x := (R.q ∘ x.1, R.p x.2)
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

/-- Total boundaries from the first quotient torus. -/
def change : R.A →* ((W → R.A) × R.B) where
  toFun := R.C.boundary
  map_one' := by ext <;> simp [Endoscopy.Principal.TorusComplex.boundary]
  map_mul' _ _ := by
    ext <;> simp [Endoscopy.Principal.TorusComplex.boundary, mul_assoc, mul_comm, mul_left_comm]

/-- Pointwise lifts of continuous total cycles in the quotient tori. -/
def liftedCycles [IsTopologicalGroup R.A] : Subgroup ((W → R.T) × R.T) where
  carrier := {x | R.C.IsCycle (R.project x)}
  one_mem' := by
    change R.C.IsCycle (R.project 1)
    rw [map_one]
    exact ⟨(R.continuous _).mpr continuous_const, by simp, by simp⟩
  mul_mem' := by
    intro x y hx hy
    change R.C.IsCycle (R.project x) at hx
    change R.C.IsCycle (R.project y) at hy
    change R.C.IsCycle (R.project (x * y))
    rw [map_mul]
    refine ⟨(R.continuous _).mpr (((R.continuous _).mp hx.1).mul ((R.continuous _).mp hy.1)),
      fun w v => ?_, fun w => ?_⟩
    · simp only [Prod.fst_mul, Pi.mul_apply, hx.2.1, hy.2.1, map_mul]
      ac_rfl
    · simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, hx.2.2, hy.2.2, mul_inv_rev]
      ac_rfl
  inv_mem' := by
    intro x hx
    change R.C.IsCycle (R.project x) at hx
    change R.C.IsCycle (R.project x⁻¹)
    rw [map_inv]
    refine ⟨(R.continuous _).mpr ((R.continuous _).mp hx.1).inv, fun w v => ?_, fun w => ?_⟩
    · simp only [Prod.fst_inv, Pi.inv_apply, hx.2.1, map_inv, mul_inv_rev, mul_comm]
    · simp only [Prod.fst_inv, Prod.snd_inv, Pi.inv_apply, map_inv, hx.2.2, mul_inv_rev, mul_comm]

/-- This kernel includes all changes of pointwise lifts. -/
def liftedBoundaries [IsTopologicalGroup R.A] : Subgroup R.liftedCycles :=
  R.change.range.comap (R.project.comp R.liftedCycles.subtype)

/-- The two-term hypercohomology group in lifted coordinates. -/
abbrev Parameters [IsTopologicalGroup R.A] := R.liftedCycles ⧸ R.liftedBoundaries

def parameter [IsTopologicalGroup R.A] : R.liftedCycles →* R.Parameters :=
  QuotientGroup.mk' R.liftedBoundaries

/-- The torus coordinate of the connecting cocycle. -/
def connecting : ((W → R.T) × R.T) →* (W → R.T) where
  toFun x w := x.1 w * (R.θ (x.1 w))⁻¹ * x.2 * (R.σ w x.2)⁻¹
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_assoc, mul_comm, mul_left_comm]

variable {ι : Type} {V : ι → Type} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
  (f : ∀ i, V i →ₜ* W)

/-- Locally central coboundaries, tested on the given local Weil groups. -/
def localKernel : Subgroup (W → R.T) where
  carrier := {c | ∀ i, ∃ z : R.T, R.p z = 1 ∧ ∀ w, c (f i w) = z * (R.σ (f i w) z)⁻¹}
  one_mem' := fun _ => ⟨1, map_one _, by simp⟩
  mul_mem' := by
    intro a b ha hb i
    obtain ⟨z,hz,h⟩ := ha i
    obtain ⟨y,hy,k⟩ := hb i
    exact ⟨z*y, by simp [hz,hy], fun w => by simp [h,k,mul_assoc,mul_comm,mul_left_comm]⟩
  inv_mem' := by
    intro a ha i
    obtain ⟨z,hz,h⟩ := ha i
    exact ⟨z⁻¹, by simp [hz], fun w => by simp [h,mul_comm]⟩

/-- Ambient quotient for comparing representatives by their local classes. -/
def localClass : (W → R.T) →* ((W → R.T) ⧸ R.localKernel f) :=
  QuotientGroup.mk' (R.localKernel f)

end DescentChart

/-- The edges on lifted classes, with the second tested against any central cocycle. -/
def DescentEdgesStatement : Prop :=
  ∀ {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    (R : DescentChart L) [IsTopologicalGroup R.A]
    {ι : Type} {V : ι → Type} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
    (f : ∀ i, V i →ₜ* W) {S : Type} [CommGroup S] (π : R.B →* S),
    (∀ x, π (R.C.d x) = 1) → center L.toMatrixLGroup ≤ R.j.range →
    (∃ g : R.A → ComplexGL L.n, Continuous g ∧ ∀ x, g (R.q x) = R.j (x * (R.θ x)⁻¹)) →
    (∀ x y : R.liftedCycles, R.parameter y = R.parameter x ↔
      ∃ b, R.project y.val = R.project x.val * R.C.boundary b) ∧
    ∃ (p₁ : R.Parameters →* S) (p₂ : R.Parameters →* ((W → R.T) ⧸ R.localKernel f)),
      ∀ x : R.liftedCycles,
        p₁ (R.parameter x) = π (R.p x.val.2) ∧
        (∀ w, π (R.C.act₁ w (R.p x.val.2)) = p₁ (R.parameter x)) ∧
        p₂ (R.parameter x) = R.localClass f (R.connecting x.val) ∧
        IsCocycle L.toMatrixLGroup (R.obstruction x.val.1 x.val.2) ∧
        ∀ a : W → R.T, (∀ w, R.p (a w) = 1) →
          (p₂ (R.parameter x) = R.localClass f a ↔
            ∀ i, Cohomologous (L.toMatrixLGroup.weilPullback (f i).toMonoidHom)
              (R.j ∘ a ∘ f i) (R.obstruction x.val.1 x.val.2 ∘ f i))

end Langlands.Stabilization.Descent
