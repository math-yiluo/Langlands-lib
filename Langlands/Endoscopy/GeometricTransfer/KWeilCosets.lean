import Langlands.Endoscopy.GeometricTransfer.KWeilSection

/-! # Normalizing Weil lifts with a prescribed complex subgroup modulo a torus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean
local notation "ω" => RealWeil.j
local notation "ι" => RealWeil.ofComplex
variable {M G : Type} [CommGroup M] [Group G] [TopologicalSpace G]

/-- A torus, a lift on the complex subgroup and an odd representative.
The square relation holds only modulo the torus. -/
structure WeilCosets (C : Characters M) (G : Type) [Group G] [TopologicalSpace G] where
  u : (M →* ℂˣ) →* G
  inj : Function.Injective u
  continuous : ∀ f : ℂˣ → (M →* ℂˣ), (∀ m, Continuous fun z => f z m) → Continuous fun z => u (f z)
  a : ℂˣ →* G
  continuous_a : Continuous a
  j : G
  commute : ∀ z x, a z * u x = u x * a z
  action : ∀ x, j * u x = u (x.comp C.τ) * j
  swap : ∀ z, j * a z = a (star z) * j
  square : j * j * (a (-1))⁻¹ ∈ u.range

namespace WeilCosets
variable {C : Characters M} (S : WeilCosets C G)

private def evaluation (m : M) : ZForm (ZForm M) :=
  MonoidHom.mk' (fun q => q m) (fun _ _ => rfl)

private def angular (l : ZForm M) : ℂˣ →* (M →* ℂˣ) := MonoidHom.mk'
  (fun z => MonoidHom.mk' (fun m => angularPoint l z (evaluation m)) (by
    intro m n
    change Circle.toUnits (phase z) ^ (l (m * n)).toAdd =
      Circle.toUnits (phase z) ^ (l m).toAdd * Circle.toUnits (phase z) ^ (l n).toAdd
    rw [map_mul, toAdd_mul, zpow_add])) (by
  intro z w; apply MonoidHom.ext; intro m
  exact DFunLike.congr_fun (map_mul (angularPoint l) z w) (evaluation m))

private theorem angular_star (l : ZForm M) (hl : l.comp C.τ = l⁻¹) (z : ℂˣ) :
    (angular l z).comp C.τ = angular l (star z) := by
  apply MonoidHom.ext; intro m
  change Circle.toUnits (phase z) ^ (l (C.τ m)).toAdd = angularPoint l (star z) (evaluation m)
  rw [angularPoint_star, show l (C.τ m) = (l m)⁻¹ from DFunLike.congr_fun hl m, toAdd_inv, zpow_neg]
  rfl

private theorem angular_neg (l : ZForm M) : angular l (-1) = signPoint l := by
  apply MonoidHom.ext; intro m
  exact DFunLike.congr_fun (angularPoint_neg_one l) (evaluation m)

private theorem invariant {d : M →* ℂˣ} (hd : S.u d = S.j * S.j * (S.a (-1))⁻¹) :
    d.comp C.τ = d := by
  have e : Commute S.j (S.a (-1)) := by
    have h : star (-1 : ℂˣ) = -1 := by
      apply Units.ext
      change star (-1 : ℂ) = -1
      rw [star_neg, star_one]
    simpa only [Commute, SemiconjBy, h] using S.swap (-1)
  apply S.inj
  apply mul_right_cancel (b := S.j)
  rw [← S.action, hd, mul_assoc _ (S.a (-1))⁻¹, ← e.inv_right.eq]
  simp only [mul_assoc]

/-- A homomorphism in the prescribed cosets on the generators. -/
structure Lift (S : WeilCosets C G) where
  c : RealWeil →* G
  continuous : Continuous c
  even : ∀ z, ∃ x, c (ι z) = S.u x * S.a z
  odd : ∃ x, c ω = S.u x * S.j

theorem nonempty [Module.Free ℤ (Additive M)] [ContinuousMul G] : Nonempty S.Lift := by
  obtain ⟨d, hd⟩ := S.square
  obtain ⟨v, l, hl, he⟩ := C.invariant_square d (S.invariant hd)
  let b : ℂˣ →* G := MonoidHom.mk' (fun z => S.u (angular l z) * S.a z) (by
    intro z w
    rw [map_mul, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (S.a z), S.commute, mul_assoc])
  have hb : Continuous b := (S.continuous (angular l) fun m =>
    continuous_angularPoint l (evaluation m)).mul S.continuous_a
  let R : WeilGenerators G := {
    a := b
    j := S.u v * S.j
    swap := by
      intro z
      change S.u v * S.j * (S.u (angular l z) * S.a z) =
        S.u (angular l (star z)) * S.a (star z) * (S.u v * S.j)
      rw [mul_assoc, ← mul_assoc S.j, S.action, angular_star l hl, mul_assoc _ S.j, S.swap,
        ← mul_assoc, ← map_mul, mul_comm v, map_mul, mul_assoc, ← mul_assoc (S.u v),
        ← S.commute, mul_assoc, mul_assoc]
    square := by
      change S.u v * S.j * (S.u v * S.j) = S.u (angular l (-1)) * S.a (-1)
      rw [angular_neg, ← he, map_mul, map_mul, hd, mul_assoc _ (S.j * S.j * _),
        inv_mul_cancel_right, ← mul_assoc, mul_assoc (S.u v) S.j, S.action]
      simp only [mul_assoc] }
  exact ⟨⟨R.hom, R.continuous_hom hb, fun z => ⟨angular l z, R.hom_complex z⟩, v, R.hom_j⟩⟩

/-- Propagate a multiplicative property from the torus and two sorts of generators. -/
theorem Lift.induction {S : WeilCosets C G} (V : S.Lift) (P : RealWeil → G → Prop)
    (hm : ∀ w v g h, P w g → P v h → P (w * v) (g * h))
    (hu : ∀ x, P 1 (S.u x)) (ha : ∀ z, P (ι z) (S.a z)) (hj : P ω S.j)
    (w : RealWeil) : P w (V.c w) := by
  have hc : ∀ z, P (ι z) (V.c (ι z)) := by
    intro z
    obtain ⟨x, hx⟩ := V.even z
    rw [hx]
    simpa only [one_mul] using hm _ _ _ _ (hu x) (ha z)
  obtain ⟨z, rfl | rfl⟩ := weil_cases w
  · exact hc z
  obtain ⟨x, hx⟩ := V.odd
  rw [map_mul, hx]
  exact hm _ _ _ _ (hc z) (by simpa only [one_mul] using hm _ _ _ _ (hu x) hj)

end WeilCosets
end Langlands.Endoscopy.GeometricTransfer.RealPhase
