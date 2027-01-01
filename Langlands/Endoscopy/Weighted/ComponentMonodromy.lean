import Langlands.Endoscopy.Weighted.ToralMonodromyCharacters
import Langlands.GroupTheory.TwistCoinvariants

/-! # Arithmetic monodromy on geometric component classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralMonodromy
open Nonstandard Representation GroupTheory Multiplicative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {D : BasedDatum} {G H C : Type*} [Group G] [Group H] [CommGroup C]
    (m : G →* D.datum.Aut) (δ : H →* D.datum.Aut) (σ : C ≃* C)

/-- Geometric components with their Frobenius action. The arithmetic image
is covered by the cosets of the geometric image given by powers of a lift. -/
structure ComponentMonodromy where
  geo : Additive C ≃+ Classes δ
  sub : δ.range ≤ m.range
  lift : G
  action : ∀ y : D.Y, σ (geo.symm (project δ y)).toMul =
    (geo.symm (project δ (LocalDuality.cocharacterAction m lift y))).toMul
  cosets : ∀ g : G, ∃ (h : H) (n : ℕ), m g = δ h * m lift ^ n

namespace ComponentMonodromy
variable {m δ σ} (P : ComponentMonodromy m δ σ)

/-- The geometric component of a cocharacter. -/
def component : D.Y →+ Additive C := P.geo.symm.toAddMonoidHom.comp (project δ).toAddMonoidHom

theorem component_surjective : Function.Surjective P.component :=
  P.geo.symm.surjective.comp (project_surjective δ)

/-- Passage from geometric to arithmetic monodromy, before taking twists. -/
def arithmetic : C →* Multiplicative (Classes m) :=
  ((push P.sub).toAddMonoidHom.comp P.geo.toAddMonoidHom).toMultiplicative

theorem arithmetic_component (y : D.Y) :
    P.arithmetic (P.component y).toMul = ofAdd (project m y) := by
  change ofAdd (push P.sub (P.geo (P.geo.symm (project δ y)))) = _
  rw [AddEquiv.apply_symm_apply, push_project]

theorem arithmetic_action (x : C) : P.arithmetic (σ x) = P.arithmetic x := by
  obtain ⟨y, hy⟩ := P.component_surjective (Additive.ofMul x)
  have he : (P.component y).toMul = x := congrArg Additive.toMul hy
  have ha : σ (P.component y).toMul = (P.component (LocalDuality.cocharacterAction m P.lift y)).toMul := P.action y
  rw [← he, ha, P.arithmetic_component, P.arithmetic_component]
  exact congrArg ofAdd (Coinvariants.mk_self_apply (LocalDuality.cocharacterAction m) P.lift y)

/-- Read a twist as an arithmetic cocharacter class. -/
def read : TwistCoinvariants σ →* Multiplicative (Classes m) :=
  QuotientGroup.lift _ P.arithmetic (by
    rintro _ ⟨x, rfl⟩
    change P.arithmetic (x * (σ x)⁻¹) = 1
    rw [map_mul, map_inv, P.arithmetic_action, mul_inv_cancel])

theorem read_component (y : D.Y) :
    P.read (twistClass σ (P.component y).toMul) = ofAdd (project m y) :=
  P.arithmetic_component y

private def twisted : D.Y →+ Additive (TwistCoinvariants σ) :=
  (twistClass σ).toAdditive.comp P.component

private theorem twisted_lift (y : D.Y) :
    P.twisted (LocalDuality.cocharacterAction m P.lift y) = P.twisted y := by
  have h : twistClass σ ((P.component y).toMul * (σ (P.component y).toMul)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [map_mul, map_inv, mul_inv_eq_one] at h
  change Additive.ofMul (twistClass σ (P.component _).toMul) = _
  rw [show (P.component (LocalDuality.cocharacterAction m P.lift y)).toMul = σ (P.component y).toMul from
    (P.action y).symm, ← h]
  rfl

private theorem twisted_pow (n : ℕ) (y : D.Y) :
    P.twisted (LocalDuality.cocharacterAction m (P.lift ^ n) y) = P.twisted y := by
  induction n with
  | zero => rw [pow_zero, map_one]; rfl
  | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, P.twisted_lift, ih]

private theorem twisted_action (g : G) (y : D.Y) : P.twisted (LocalDuality.cocharacterAction m g y) = P.twisted y := by
  obtain ⟨h, n, he⟩ := P.cosets g
  have ha : LocalDuality.cocharacterAction m g y = LocalDuality.cocharacterAction δ h (LocalDuality.cocharacterAction m (P.lift ^ n) y) := by
    change (m g).coweightEquiv.symm y = (δ h).coweightEquiv.symm ((m (P.lift ^ n)).coweightEquiv.symm y)
    rw [he, map_pow]
    exact DFunLike.congr_fun (map_mul
      (LocalDuality.cocharacterAction (MonoidHom.id D.datum.Aut)) (δ h) (m P.lift ^ n)) y
  have hc (z : D.Y) : P.component (LocalDuality.cocharacterAction δ h z) = P.component z :=
    congrArg P.geo.symm (Coinvariants.mk_self_apply (LocalDuality.cocharacterAction δ) h z)
  rw [ha, ← P.twisted_pow n y]
  change (twistClass σ).toAdditive (P.component _) = _
  rw [hc]
  rfl

private def write : Classes m →ₗ[ℤ] Additive (TwistCoinvariants σ) :=
  Coinvariants.lift _ P.twisted.toIntLinearMap (fun g => LinearMap.ext (P.twisted_action g))

/-- Frobenius coinvariants on components coincide with arithmetic coinvariants. -/
def equiv : Additive (TwistCoinvariants σ) ≃+ Classes m where
  toFun := P.read.toAdditive
  invFun := P.write
  left_inv x := by
    obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective (twistChange σ).range x.toMul
    obtain ⟨y, hy⟩ := P.component_surjective (Additive.ofMul a)
    have he : twistClass σ (P.component y).toMul = x.toMul := by rw [hy]; exact ha
    change P.write (P.read x.toMul).toAdd = x
    rw [← he, P.read_component]
    exact congrArg Additive.ofMul he
  right_inv z := by
    obtain ⟨y, rfl⟩ := project_surjective m z
    exact congrArg Multiplicative.toAdd (P.read_component y)
  map_add' := map_add P.read.toAdditive

theorem equiv_component (y : D.Y) :
    P.equiv (Additive.ofMul (twistClass σ (P.component y).toMul)) = project m y :=
  congrArg Multiplicative.toAdd (P.read_component y)

end ComponentMonodromy
end Langlands.Endoscopy.Weighted.ToralMonodromy
