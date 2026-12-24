import Langlands.Endoscopy.Archimedean.EllipticMultiplier

/-! # Removing the fixed split character of a unitary multiplier -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
  {B : TwistedSpace G X} {ω ω' ω'' : G →* ℂ} {n : ℕ}

namespace Multiplier

variable (C : Multiplier B ω ω')

/-- Product in the order of successive changes of twisting character. -/
def trans (D : Multiplier B ω' ω'') : Multiplier B ω ω'' where
  char := C.char * D.char
  continuous := C.continuous.mul D.continuous
  factor γ := C.factor γ * D.factor γ
  nonzero γ := mul_ne_zero (C.nonzero γ) (D.nonzero γ)
  left g γ := by simp only [C.left, D.left, MonoidHom.mul_apply]; ring
  right γ g := by
    simp only [MonoidHom.mul_apply]
    calc
      _ = C.factor (B.right γ g) * ω g * D.factor (B.right γ g) := by ring
      _ = D.factor (B.right γ g) * ω' g * C.factor γ * C.char g := by rw [C.right]; ring
      _ = _ := by rw [D.right]; ring

/-- Divide by the height multiplier attached to `z`. -/
def removeShift (H : Height B n) (z : PW.imaginary n) : Multiplier B ω ω' :=
  C.trans (H.twist ω' z).reverse

theorem removeShift_norm (hc : ∀ γ, ‖C.factor γ‖ = 1) (H : Height B n)
    (z : PW.imaginary n) (γ : X) : ‖(C.removeShift H z).factor γ‖ = 1 := by
  change ‖C.factor γ * ((H.twist ω' z).reverse.factor γ)‖ = 1
  rw [norm_mul, hc, (H.twist ω' z).reverse_norm (H.twist_norm ω' z), one_mul]

end Multiplier

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G]

/-- Real coordinates on the fixed split component read from the group height. -/
def Height.splitMap (H : Height B n) (R : RealReductiveGroup 𝔸 G)
    (a : fixedSplit R B) (i : Fin n) : ℝ := (H.group a i).re

/-- A single imaginary shift normalizes the change of character on every
elliptic parameter, with the same translation law on all twist families. -/
def MultiplierNormalizationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} {n : ℕ} (H : Height B n),
    (∀ γ, Continuous (B.ad γ)) → H.SplitCoordinates R →
    IsHomeomorph (H.splitMap R) ∧
    ∀ {ω ω' : G →* ℂ} (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1),
      ∃! z : PW.imaginary n,
        (∀ a ∈ fixedSplit R B, C.char a = H.character z a) ∧
        (∀ a ∈ fixedSplit R B, (C.removeShift H z).char a = 1) ∧
        ∀ p : NormalizerLift.{u,v,w} B ω,
          let q := p.modify (C.removeShift H z) (C.removeShift_norm hc H z)
          (q.IsEllipticZero P₀ ↔ p.IsEllipticZero P₀) ∧
          ∀ t : PW.imaginary n, (p.twist H t).modify C hc = q.twist H (t + z)

end Langlands.Endoscopy.Archimedean
