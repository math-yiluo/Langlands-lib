import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMatch
import Langlands.Endoscopy.GenericIntertwining.ClassicalAdjointSemisimple

/-! # Compact diagonal coordinates for the short unitary roots -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ArchimedeanClassical (component)
open scoped Classical

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ

universe u v d

namespace SmoothModel.Wall.Heisenberg

open ComplexKernel (SU)

variable {n : ℕ} {L : Levi .linear n} {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]
  [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {S P Q : ParabolicPair R} {i j : Fin n}
  {F : ClassicalTits.Frame .linear n ℂ G}
  {τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {φ : ClassicalAdjoint.Parameter L .unitary component}

/-- Compact coordinate under restriction of scalars. At a fixed index the
coordinate is squared. -/
def compactCoordinate (i : Fin n) (z : ℂˣ) := torus .linear ℂ (axis i + axis i.rev) z

/-- Match the compact coordinates with the entries of the parameter over the
complex Weil subgroup. Only the first half and the middle index are needed. -/
def CoordinateAction (F : ClassicalTits.Frame .linear n ℂ G)
    (τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (φ : ClassicalAdjoint.Parameter L .unitary component) : Prop :=
  ∀ i : Fin n, i ≤ i.rev → ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
    ∃ g : S.zeroLeviSubgroup, (g : G) ∈ R.maximalCompact ∧
      F.read g = compactCoordinate i z ∧
      ∀ v, τ.action g v = (φ.toFun (RealWeil.ofComplex z)).val i i • v

theorem CoordinateAction.pair (h : CoordinateAction F τ φ) (hf : F.Faithful)
    (hi : i ≤ i.rev) (hj : j ≤ j.rev) {z : ℂˣ} (hz : ‖(z : ℂ)‖ = 1)
    {g : G} (hg : F.read g = compactCoordinate i z * compactCoordinate j z⁻¹) :
    g ∈ R.maximalCompact ∧ ∃ m : S.zeroLeviSubgroup, g = m ∧
      ∀ v, τ.action m v = ((φ.toFun (RealWeil.ofComplex z)).val i i *
        (φ.toFun (RealWeil.ofComplex z))⁻¹.val j j) • v := by
  obtain ⟨x,hx,h₁,hxv⟩ := h i hi z hz
  obtain ⟨y,hy,h₂,hyv⟩ := h j hj z⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, hz, inv_one])
  have he : g = (x : G) * y := hf.1 (by rw [hg, hf.2.2, h₁, h₂])
  refine ⟨he.symm ▸ R.maximalCompact.mul_mem hx hy,x*y,he,fun v => ?_⟩
  rw [map_mul]
  change τ.action x (τ.action y v) = _
  rw [hyv, hxv, map_inv,
    φ.toFun_inv (show component (RealWeil.ofComplex z) = 1 from rfl), mul_smul]

/-- A rank-one map in exponential frames with compact diagonal specified by
its ambient matrix. No action of the inducing representation is part of this chart. -/
structure CoordinateChart (F : ClassicalTits.Frame .linear n ℂ G) (B : RootBases S)
    (a : WeylLift S P) (b : WeylLift S Q) (J : P.splitPart) (i j : Fin n) where
  hom : U₃ →ₜ* G
  compact : ∀ k : SU, hom (compactBlock k) ∈ R.maximalCompact
  lower : Frame (a.ratio b)
  upper : Frame (a.ratio b).inverseLift
  lower_eq : ∀ x, hom (lowerMatrix x) = (lower.rep B b x : G)
  upper_eq : ∀ x, hom (upperMatrix x) = (upper.rep B a x : G)
  split : ∀ t : ℝ, hom (splitMatrix t) = P.splitPartExp (t • J)
  diagonal : ∀ z : ℂˣ, ‖(z : ℂ)‖ = 1 →
    F.read (hom (SU21.m ℝ ℂ z)) = compactCoordinate i z * compactCoordinate j z⁻¹

namespace CoordinateChart

variable {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q} {J : P.splitPart}
  (c : CoordinateChart F B a b J i j) (hf : F.Faithful) (ha : a.rep = 1)
  (h : CoordinateAction F τ φ) (ht : Twist.unitary.Fits L) (hl : Function.Injective L.level)
  (hij : i < j) (hj : j.rev = j)

include hf ha h in
theorem action : TorusAction c.hom (a.act τ)
    ((diagonalChain ht hl (below_reverse hij hj).ne hj).planeCharacter φ.unitaryAngular) := by
  intro z hz
  let t := diagonalChain ht hl (below_reverse hij hj).ne hj
  obtain ⟨hk,m,hm,hv⟩ := h.pair hf (below_reverse hij hj).le hj.symm.le hz (c.diagonal z hz)
  refine ⟨hk,a.levi.symm m,?_,fun v => ?_⟩
  · have he := a.conjM (a.levi.symm m)
    rw [a.levi.apply_symm_apply, ha, inv_one, one_mul, mul_one] at he
    exact hm.trans he
  · change τ.action (a.levi (a.levi.symm m)) v =
      ((t.planeCharacter φ.unitaryAngular).character z : ℂ) • v
    rw [a.levi.apply_symm_apply, hv, (t.planeCharacter φ.unitaryAngular).character_eq,
      hz, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one, ← t.angular_weight φ hz]
    rfl

/-- Insert the compact diagonal action into the rank-one realization. -/
def realization (hw : (a.ratio b).rep = 1) : Realization (a.ratio b) B a b (a.act τ) J
    ((diagonalChain ht hl (below_reverse hij hj).ne hj).planeCharacter φ.unitaryAngular).weight :=
  ⟨hw, c.hom, c.compact, c.lower, c.upper, c.lower_eq, c.upper_eq, c.split,
    (c.action hf ha h ht hl hij hj).phase⟩

end CoordinateChart
end SmoothModel.Wall.Heisenberg

namespace ArchimedeanClassical.PinnedPath

open ArchimedeanFactors SmoothModel.Wall.Heisenberg

variable {n : ℕ} {L M N : Levi .linear n} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Coord .linear n) (Coord .linear n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord .linear n) (Coord .linear n) K) G}
  {S U V : ParabolicPair R} {p q : Signed n} {F : ClassicalTits.Frame .linear n ℂ G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (ht : Twist.unitary.Fits L) (hl : Function.Injective L.level)
  {i j : Fin n} (hij : i < j) (hj : j.rev = j)
  (φ : ClassicalAdjoint.Parameter L .unitary component) (hφ : φ.Bounded)
  {X Y : S.splitPart} {B : RootBases S}
  {τ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

local notation "l" => chamber X
local notation "r" => chamber Y
local notation "Ξ" => fineSpectrum (Z.grading H 1) ht φ hφ
local notation "α" => Z.unitaryAxisRay i

include hl hij hj in
/-- For a chamber crossing, the coordinate action and the matrix chart give the
multipliable root criterion on either ray. -/
theorem unitary_mixed_of_chart (h : CoordinateAction F τ φ)
    {δ : Module.Dual ℝ S.splitPart} {J : (l).pair.splitPart}
    (hs : (δ = α ∧ J = Z.unitarySplit l i) ∨ (δ = -α ∧ J = -Z.unitarySplit l i))
    (c : CoordinateChart F B (l).lift (r).lift J i j) :
    Wall.MixedRootWithHeisenberg ((l).lift.ratio (r).lift) B (l).lift (r).lift ((l).lift.act τ)
      ((Ξ).blocks δ) ((Ξ).axisAt l δ) :=
  Z.unitary_mixed H ht hl hij hj φ hφ hs (c.realization Z.frame.faithful
    (show (chamber X).lift.rep = 1 from rfl) h ht hl hij hj (chamber_ratio_rep X Y))

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
