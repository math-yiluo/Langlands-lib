import Langlands.Endoscopy.Real.RealEllipticStableStatement
import Langlands.Endoscopy.Real.RealEllipticPairingStatement

/-! # The twisted cohomology invariant of a marked real elliptic embedding -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticCohomology EllipticPlanes

namespace EllipticPlanes

variable {m : ℕ} {d : ℝˣ} {s t : PairSigns m}

/-- Exchange the two isotropic axes of the last plane only. -/
def lastSwap (m : ℕ) : Pairs m ≃ₗ[ℂ] Pairs m :=
  let f : Pairs m → Pairs m := fun x i => match i with
    | some j => x (some j)
    | none => (x none).swap
  { toFun := f
    invFun := f
    left_inv := by intro x; funext i; cases i <;> rfl
    right_inv := by intro x; funext i; cases i <;> rfl
    map_add' := by intro x y; funext i; cases i <;> rfl
    map_smul' := by intro a x; funext i; cases i <;> rfl }

theorem cross_lastSwap (x y : Pairs m) :
    cross (lastSwap m x) (lastSwap m y) = cross x y := by
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | some i => rfl
  | none => exact add_comm _ _

theorem lastSwap_scale (a : Points m) (x : Pairs m) :
    lastSwap m (scale a x) = scale (theta m a) (lastSwap m x) := by
  funext i
  cases i with
  | some i => rfl
  | none => simp [lastSwap, scale, theta, ellipticReflection, pairScale]

namespace ComplexChart

variable {e : Chart d s} {f : Chart d t} (E : ComplexChart e) (F : ComplexChart f)

def mirror : full m (complexUnit d) :=
  ⟨E.coord.trans ((lastSwap m).trans E.coord.symm), by
    intro x y
    change pairing _ _ (E.coord.symm (lastSwap m (E.coord x)))
      (E.coord.symm (lastSwap m (E.coord y))) = pairing _ _ x y
    rw [← E.isometry, E.coord.apply_symm_apply, E.coord.apply_symm_apply, cross_lastSwap, E.isometry]⟩

theorem mirror_apply (x : Space m ℂ) :
    E.coord (E.mirror.val x) = lastSwap m (E.coord x) := E.coord.apply_symm_apply _

theorem mirror_rotate (a : Points m) : E.mirror * E.rotate a = E.rotate (theta m a) * E.mirror := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply E.coord.injective
  change E.coord (E.mirror.val ((E.rotate a).val x)) =
    E.coord ((E.rotate (theta m a)).val (E.mirror.val x))
  rw [mirror_apply, rotate_apply, lastSwap_scale, rotate_apply, mirror_apply]

theorem transition_mirror : E.transition F * E.mirror = F.mirror * E.transition F := by
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply F.coord.injective
  change F.coord ((E.transition F).val (E.mirror.val x)) =
    F.coord (F.mirror.val ((E.transition F).val x))
  rw [transition_apply, mirror_apply, mirror_apply, transition_apply]

def twisted (a : Points m) : full m (complexUnit d) := E.rotate a * E.mirror

theorem twisted_injective : Function.Injective E.twisted :=
  fun _ _ h => E.rotate_injective (mul_right_cancel h)

/-- The complex twisted element is the scalar extension of the given real isometry. -/
def Realizes (δ : full m d) (u : CompactElliptic m) : Prop :=
  ∀ x : Space m ℝ, (E.twisted (includeCircle m u)).val (realVector x) = realVector (δ.val x)

theorem transition_twisted (a : Points m) :
    E.transition F * E.twisted a = F.twisted a * E.transition F := by
  rw [twisted, twisted, ← mul_assoc, transition_intertwines, mul_assoc, transition_mirror, mul_assoc]

theorem rotate_twisted (a b : Points m) :
    E.rotate a * E.twisted (b / (a / theta m a)) = E.twisted b * E.rotate a := by
  have ha : a * (b / (a / theta m a)) = b * theta m a := by
    rw [div_div_eq_mul_div, mul_div_cancel]
  rw [twisted, twisted, ← mul_assoc, ← map_mul, ha, map_mul, mul_assoc, mul_assoc, mirror_rotate]

/-- Both pieces of a representative, with the cocycle recorded before inversion. -/
def Represents (g : full m (complexUnit d)) (u : CompactElliptic m) (p : cycles m) : Prop :=
  E.HasCocycle g p.val.1 ∧ g * E.twisted p.val.2 = F.twisted (includeCircle m u) * g

theorem represents_unique {g : full m (complexUnit d)} {u : CompactElliptic m} {p q : cycles m}
    (hp : E.Represents F g u p) (hq : E.Represents F g u q) : p = q := by
  apply Subtype.ext
  exact Prod.ext (E.cocycle_unique hp.1 hq.1)
    (E.twisted_injective (mul_left_cancel (hp.2.trans hq.2.symm)))

theorem represents_change (u : CompactElliptic m) (a : Points m) :
    E.Represents F (E.transition F * E.rotate a) u
      (representative m (t / s, u) / boundary m a) := by
  constructor
  · change E.HasCocycle _ (ellipticSigns m (t / s) / (a / sigma m a))
    rw [div_eq_mul_inv _ (a / sigma m a), inv_div]
    exact E.cocycle_formula F a
  · change E.transition F * E.rotate a * E.twisted (includeCircle m u / (a / theta m a)) = _
    rw [mul_assoc, rotate_twisted, ← mul_assoc, transition_twisted, mul_assoc]

theorem invariant (hs : RealEllipticStableStatement) {g : full m (complexUnit d)}
    (hg : E.Intertwines F g) (u : CompactElliptic m) :
    ∃! p : cycles m, E.Represents F g u p ∧
      classOf m p = comparison m (t / s, fun i => u (some i)) := by
  obtain ⟨a, rfl, _⟩ := hs m d s t e f E F g hg
  have hp := E.represents_change F u a
  refine ⟨_, ⟨hp, ?_⟩, fun _ hq => E.represents_unique F hq.1 hp⟩
  rw [map_div, (classOf_eq_one _).mpr ⟨a, rfl⟩, div_one, class_representative]

open EllipticPairing
open EllipticWeil (normalClass)

theorem pairing (hs : RealEllipticStableStatement) {g : full m (complexUnit d)}
    (hg : E.Intertwines F g) {u : CompactElliptic m} {p : cycles m} (hp : E.Represents F g u p)
    {P : Pairing m} (hn : Normalized P) (r : PairSigns m) (b : Half m → ℕ) (hb : b none = 0) :
    (P (normalClass m (frequency r b)⁻¹) (classOf m p))⁻¹ =
      signLabel m (t / s) r * ellipticCharacter b u := by
  obtain ⟨q, ⟨hq, he⟩, _⟩ := E.invariant F hs hg u
  have hz : (t / s)⁻¹ = t / s := ellipticSigns_injective m (by rw [map_inv, ellipticSigns_inv])
  rw [E.represents_unique F hp hq, he, ← class_representative]
  simpa only [opposite, hz] using hn.opposite_eq r (t / s) b hb u

end ComplexChart

end EllipticPlanes

/-- The real isometries inducing the last inversion on the marked torus are exactly
its twists by the last swap, and belong to the determinant-minus-one component. -/
def RealEllipticTwistedInvariantStatement : Prop :=
  ∀ (m : ℕ) (d : ℝˣ) (s : PairSigns m) (e : Chart d s) (E : ComplexChart e),
    (∀ u : CompactElliptic m, ∃! δ : full m d, δ ∉ special m d ∧ E.Realizes δ u) ∧
    (∀ δ : full m d, (∀ u, δ * e.rotate u = e.rotate (compactReflection m u) * δ) ↔
      δ ∉ special m d ∧ ∃! u : CompactElliptic m, E.Realizes δ u)

open EllipticPairing
open EllipticWeil (normalClass)

theorem RealEllipticTwistedInvariantStatement.evaluate (h : RealEllipticTwistedInvariantStatement)
    (hs : RealEllipticStableStatement) {m : ℕ} {d : ℝˣ} {s t : PairSigns m}
    {e : Chart d s} {f : Chart d t} (E : ComplexChart e) (F : ComplexChart f)
    (g : special m (complexUnit d)) (hg : E.Intertwines F g.val)
    (δ : full m d) (hδ : ∀ u, δ * f.rotate u = f.rotate (compactReflection m u) * δ)
    {P : Pairing m} (hn : Normalized P) :
    δ ∉ special m d ∧ ∃! u : CompactElliptic m, F.Realizes δ u ∧
      ∃! p : cycles m, E.Represents F g.val u p ∧
        ∀ (r : PairSigns m) (b : Half m → ℕ), b none = 0 →
          (P (normalClass m (frequency r b)⁻¹) (classOf m p))⁻¹ =
            signLabel m (t / s) r * ellipticCharacter b u := by
  obtain ⟨ho, u, hu, huniq⟩ := ((h m d t f F).2 δ).mp hδ
  obtain ⟨p, ⟨hp, _⟩, _⟩ := E.invariant F hs hg u
  exact ⟨ho, u, ⟨hu, p, ⟨hp, E.pairing F hs hg hp hn⟩,
    fun _ hq => E.represents_unique F hq.1 hp⟩, fun _ hv => huniq _ hv.1⟩

end Langlands.Endoscopy.Real
