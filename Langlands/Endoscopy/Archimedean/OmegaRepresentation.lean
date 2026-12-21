import Langlands.Endoscopy.Archimedean.PaleyWienerEstimate
import Langlands.Endoscopy.TwistedSpace
import Langlands.Representation.RealReductive.Character
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Hilbert space omega-representations and height twists -/

noncomputable section
open MeasureTheory Langlands.RealReductive Langlands.Archimedean

namespace Langlands.Endoscopy.Archimedean

universe u v w

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]

/-- A unitary twisting character, viewed as a complex valued homomorphism. -/
def UnitaryCharacter (ω : G →* ℂ) : Prop := Continuous ω ∧ ∀ g, ‖ω g‖ = 1

/-- MW IV.1.2 covariance on a Hilbert representation. The finite length and
admissibility conditions are imposed by `OmegaRepresentation.AdmissibleFinite`. -/
structure OmegaRepresentation (B : TwistedSpace G X) (ω : G →* ℂ) where
  ordinary : HilbertRepresentation.{u,w} G
  op : X → (ordinary.Space →L[ℂ] ordinary.Space)
  invertible : ∀ γ, IsUnit (op γ)
  left : ∀ g γ x, op (B.left g γ) x = ordinary.action g (op γ x)
  right : ∀ γ g x, op (B.right γ g) x = ω g • op γ (ordinary.action g x)

/-- Scalar modifications of the ordinary and twisted operators. The two
characters allow the change from `ω` to the trivial character in IV.1.6. -/
structure Multiplier (B : TwistedSpace G X) (ω ω' : G →* ℂ) where
  char : G →* ℂ
  continuous : Continuous char
  factor : X → ℂ
  nonzero : ∀ γ, factor γ ≠ 0
  left : ∀ g γ, factor (B.left g γ) = char g * factor γ
  right : ∀ γ g, factor (B.right γ g) * ω g = ω' g * factor γ * char g

variable {B : TwistedSpace G X} {ω ω' : G →* ℂ}

namespace OmegaRepresentation

variable (π : OmegaRepresentation.{u,v,w} B ω)

section RealGroup
variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

/-- Admissibility for the chosen maximal compact and finite length of the
Harish-Chandra module of the ordinary action. -/
def AdmissibleFinite : Prop :=
  IsAdmissibleLC π.ordinary.action R.maximalCompact ∧
    (GKModule.ofRepresentation π.ordinary.toFrechet (harishChandraKAction R _)
      (harishChandraLieAction R _) (isHarishChandraModuleOf_harishChandra R _)).HasFiniteLength

/-- Smooth compactly supported functions on the bitorsor in group charts. -/
def tests (B : TwistedSpace G X) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ δ, (fun g => f (B.left g δ)) ∈ GlobalTestFunction R}
  zero_mem' := fun _ => (GlobalTestFunction R).zero_mem
  add_mem' hf hg δ := (GlobalTestFunction R).add_mem (hf δ) (hg δ)
  smul_mem' c _ hf δ := (GlobalTestFunction R).smul_mem c (hf δ)

end RealGroup

/-- The graph of the twisted trace in the chart `g ↦ gδ`, with the group
measure restricted to the top subgroup as in `RealReductive.HasGlobalTrace`. -/
def HasTrace [MeasurableSpace G] [BorelSpace G] (δ : X) (μ : Measure G)
    (f : X → ℂ) (c : ℂ) : Prop :=
  HasTwistedTraceOn π.ordinary.action (⊤ : Subgroup G) (μ.comap Subtype.val)
    (fun g => f (B.left g δ)) (π.op δ) c

/-- Twist the ordinary action on the same Hilbert space. -/
abbrev modifyOrdinary (M : Multiplier B ω ω') : HilbertRepresentation.{u,w} G where
  Space := π.ordinary.Space
  action :=
    { toFun := fun g => M.char g • π.ordinary.action g
      map_one' := by simp
      map_mul' := by intro g h; simp only [map_mul, smul_mul_smul_comm] }
  continuous_action := by
    change Continuous fun p : G × π.ordinary.Space => M.char p.1 • π.ordinary.action p.1 p.2
    exact (M.continuous.comp continuous_fst).smul π.ordinary.continuous_action

/-- Modify the twisted action along with the ordinary action. -/
def modify (M : Multiplier B ω ω') : OmegaRepresentation.{u,v,w} B ω' where
  ordinary := π.modifyOrdinary M
  op γ := M.factor γ • π.op γ
  invertible γ := (π.invertible γ).smul (Units.mk0 _ (M.nonzero γ))
  left g γ x := by
    change M.factor (B.left g γ) • π.op (B.left g γ) x =
      M.char g • π.ordinary.action g (M.factor γ • π.op γ x)
    rw [M.left, π.left, map_smul, mul_smul]
  right γ g x := by
    change M.factor (B.right γ g) • π.op (B.right γ g) x =
      ω' g • M.factor γ • π.op γ (M.char g • π.ordinary.action g x)
    rw [π.right, map_smul, ← mul_smul, M.right, mul_smul, mul_smul]

end OmegaRepresentation

/-- Height functions in real orthonormal coordinates inside the complexification.
The two covariance laws use the projected group height. -/
structure Height (B : TwistedSpace G X) (n : ℕ) where
  group : G → PW.Parameter n
  space : X → PW.Parameter n
  real_group : ∀ g, PW.realPart (group g) = group g
  real_space : ∀ γ, PW.realPart (space γ) = space γ
  continuous : Continuous group
  mul : ∀ g h, group (g * h) = group g + group h
  left : ∀ g γ, space (B.left g γ) = group g + space γ
  right : ∀ γ g, space (B.right γ g) = space γ + group g

namespace Height
variable {n : ℕ} (H : Height B n)

/-- The exponential of the complex bilinear pairing, without conjugation. -/
def exponential (z a : PW.Parameter n) : ℂ := Complex.exp (∑ i, z i * a i)

theorem exponential_add (z a b : PW.Parameter n) :
    exponential z (a + b) = exponential z a * exponential z b := by
  simp [exponential, mul_add, Finset.sum_add_distrib, Complex.exp_add]

/-- The character on the ordinary group determined by a complex parameter. -/
def character (z : PW.Parameter n) : G →* ℂ where
  toFun g := exponential z (H.group g)
  map_one' := by
    have h : H.group 1 = 0 := by simpa using (H.mul 1 1).symm
    simp [h, exponential]
  map_mul' := by intro g h; rw [H.mul, exponential_add]

/-- The simultaneous twist in MW IV.1.2. -/
def twist (ω : G →* ℂ) (z : PW.Parameter n) : Multiplier B ω ω where
  char := H.character z
  continuous := by
    change Continuous fun g => Complex.exp (∑ i, z i * H.group g i)
    have h := H.continuous
    fun_prop
  factor γ := exponential z (H.space γ)
  nonzero _ := Complex.exp_ne_zero _
  left g γ := by rw [H.left, exponential_add]; rfl
  right γ g := by
    change exponential z (H.space (B.right γ g)) * ω g =
      ω g * exponential z (H.space γ) * exponential z (H.group g)
    rw [H.right, exponential_add]
    ring

end Height

/-- Multiplication by the character in the chart based at `δ`, for the
coboundary case of MW IV.1.6. -/
def Multiplier.untwist (δ : X) (μ : G →* ℂ) (hc : Continuous μ)
    (hω : ∀ g, μ (B.ad δ g) * ω g = μ g) : Multiplier B ω 1 where
  char := μ
  continuous := hc
  factor γ := μ ((B.chart δ).symm γ)
  nonzero γ := (isUnit_iff_ne_zero.mp (Group.isUnit _ |>.map μ))
  left g γ := by
    obtain ⟨a,rfl⟩ := (B.chart δ).surjective γ
    change μ ((B.chart δ).symm (B.left g (B.left a δ))) = μ g * μ ((B.chart δ).symm (B.chart δ a))
    rw [← B.mul_left]
    change μ ((B.chart δ).symm (B.chart δ (g * a))) = _
    simp
  right γ g := by
    obtain ⟨a,rfl⟩ := (B.chart δ).surjective γ
    have h : B.left (B.ad δ g) δ = B.right δ g := (B.chart δ).apply_symm_apply _
    change μ ((B.chart δ).symm (B.right (B.left a δ) g)) * ω g =
      (1 : G →* ℂ) g * μ ((B.chart δ).symm (B.chart δ a)) * μ g
    rw [B.commute, ← h, ← B.mul_left]
    change μ ((B.chart δ).symm (B.chart δ (a * B.ad δ g))) * ω g = _
    simp [mul_assoc, hω]

/-- Equality of trace graphs for the simultaneous modification of operators
and tests, including all complex height twists and the coboundary reduction. -/
def OmegaTraceTwistStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] (B : TwistedSpace G X) (ω ω' : G →* ℂ)
    (π : OmegaRepresentation.{u,v,w} B ω) (M : Multiplier B ω ω')
    (δ : X) (μ : Measure G) (f : X → ℂ) (c : ℂ),
    (π.HasTrace δ μ f c → ∀ d, π.HasTrace δ μ f d → c = d) ∧
    ((π.modify M).HasTrace δ μ f c ↔ π.HasTrace δ μ (fun γ => M.factor γ * f γ) c) ∧
    ((π.modify M).HasTrace δ μ (fun γ => (M.factor γ)⁻¹ * f γ) c ↔ π.HasTrace δ μ f c)

end Langlands.Endoscopy.Archimedean
