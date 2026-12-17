import Langlands.Endoscopy.Principal.TorusComplex
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # The character on the descended stabilizer from a torus complex -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal StableOrbit TwistedConjugacy LocalDuality

variable {Γ U V W U' V' : Type*} [Group Γ] [TopologicalSpace Γ]
  [CommGroup U] [CommGroup V] [Group W] [CommGroup U'] [CommGroup V']

/-- An equivariant map into the degree-zero kernel of a Galois complex.
For twisted transfer, the image of the descended torus in `Tsc` is killed
by the differential to `Tad` induced by `1 - θ`. -/
structure KernelTorusMap (A : Type*) [CommGroup A] [MulDistribMulAction Γ A]
    (C : TorusComplex Γ U V) where
  incl : A →* U
  equivariant : ∀ (σ : Γ) (a : A), incl (σ • a) = C.act₀ σ (incl a)
  killed : ∀ a, C.d (incl a) = 1
  regular : ∀ f : Γ → A, IsLocallyConstant f → C.regular (incl ∘ f)

namespace KernelTorusMap
variable {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]
  {C : TorusComplex Γ U V} {D : TorusComplex W U' V'}
  (j : KernelTorusMap A C) (P : TorusComplex.Pairing C D)
  {y : (W → U') × V'} (hy : D.IsCycle y)

/-- Image of a transporter cocycle in the two-term complex. -/
def push (z : Cocycle Γ A) : (Γ → U) × V := (j.incl ∘ z.val, 1)

theorem cycle (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) : C.IsCycle (j.push z) := by
  refine ⟨j.regular _ hz, fun σ τ => ?_, fun σ => ?_⟩
  · simp only [push, Function.comp_apply, z.property, map_mul, j.equivariant]
  · simp [push, j.killed]

theorem push_mul (z t : Cocycle Γ A) : j.push (mulCocycle z t) = j.push z * j.push t := by
  ext σ <;> simp [push, mulCocycle]

theorem push_change (z t : Cocycle Γ A) (a : A)
    (h : ∀ σ, t.val σ = a⁻¹ * z.val σ * σ • a) :
    j.push t = j.push z * C.boundary (j.incl a) := by
  ext σ <;> simp [push, TorusComplex.boundary, h, j.equivariant, j.killed, mul_assoc, mul_left_comm]

private def eval (c : LocallyConstantH1 Γ A) (y : (W → U') × V') : ℂˣ :=
  P.pair (j.push (Classical.choose c.property)) y

include hy in
private theorem eval_class (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) :
    j.eval P (lcClass z hz) y = P.pair (j.push z) y := by
  let c := lcClass z hz
  let t := Classical.choose c.property
  obtain ⟨ht, he⟩ := Classical.choose_spec c.property
  obtain ⟨a, ha⟩ := Quotient.exact (show (Quotient.mk _ z : H1 Γ A) = Quotient.mk _ t from he.symm)
  have heq := j.push_change z t a ha
  change P.pair (j.push t) y = _
  rw [heq]
  exact P.change_left _ _ _ (j.cycle z hz) hy (heq ▸ j.cycle t ht)

/-- Restriction of the pairing against a fixed dual cycle to locally constant
first cohomology of the descended torus. -/
def character (hy : D.IsCycle y) : LocallyConstantH1 Γ A →* ℂˣ :=
  MonoidHom.mk' (fun c => j.eval P c y) (by
    rintro ⟨_, z, hz, rfl⟩ ⟨_, t, ht, rfl⟩
    have hzt : IsLocallyConstant (mulCocycle z t).val := hz.mul ht
    change j.eval P (lcClass (mulCocycle z t) hzt) y =
      j.eval P (lcClass z hz) y * j.eval P (lcClass t ht) y
    rw [j.eval_class P hy, j.eval_class P hy, j.eval_class P hy, j.push_mul]
    apply P.mul_left _ _ _ (j.cycle z hz) (j.cycle t ht) _ hy
    rw [← j.push_mul]
    exact j.cycle _ hzt)

theorem character_class (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) :
    j.character P hy (lcClass z hz) = P.pair (j.push z) y := j.eval_class P hy z hz

/-- If the transported geometric representative times the transporter cycle
is the old one up to a boundary, the inverse pairing changes by the positive
power of the restricted character. -/
theorem inverse_pair_change {x x' : (Γ → U) × V} (hx : C.IsCycle x) (hx' : C.IsCycle x')
    (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) (u : U)
    (hm : C.IsCycle (x' * j.push z)) (he : x' * j.push z = x * C.boundary u) :
    (P.pair x' y)⁻¹ = (P.pair x y)⁻¹ * j.character P hy (lcClass z hz) := by
  have h := P.mul_left _ _ _ hx' (j.cycle z hz) hm hy
  rw [he, P.change_left _ _ _ hx hy (he ▸ hm)] at h
  rw [j.character_class, h, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

theorem inverse_pair_transport {x x' : (Γ → U) × V} (hx : C.IsCycle x) (hx' : C.IsCycle x')
    (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) (he : x' * j.push z = x) :
    (P.pair x' y)⁻¹ = (P.pair x y)⁻¹ * j.character P hy (lcClass z hz) := by
  have h := P.mul_left _ _ _ hx' (j.cycle z hz) (he.symm ▸ hx) hy
  rw [he] at h
  rw [j.character_class, h, mul_inv, mul_assoc, inv_mul_cancel, mul_one]

end KernelTorusMap
end Langlands.Endoscopy.Weighted
