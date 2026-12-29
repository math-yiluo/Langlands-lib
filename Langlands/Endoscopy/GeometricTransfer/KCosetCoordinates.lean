import Langlands.Endoscopy.GeometricTransfer.KMatrixTorus
import Langlands.Endoscopy.GeometricTransfer.KSectionCoordinates

/-! # Comparison modulo endoscopic representatives and torus conjugacy -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
open scoped Pointwise
local notation "Γ" => GaloisSide ℝ
variable {A B M N : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] [CommGroup N] {D : Coordinates conjugation A B}
  {P : Presentation D M} {X : P.Difference} {L : TwistedMatrixLGroup RealWeil}
  {α : RealWeil → ComplexGL L.n} {E E' : EndoscopicDatum L α}

/-- Coordinates using representatives in the extension, without fixing a section there. -/
def CosetCoordinates (E : EndoscopicDatum L α) (u : ComplexDual M →* ComplexGL L.n)
    (n : RealWeil →* ComplexGL L.n) (b : Arrow.Y M M) : Prop :=
  (∀ w, ((u (b.1 w))⁻¹ * n w, w) ∈ E.group) ∧ E.s = u b.2 * L.twist

namespace Presentation.Difference

/-- The intersection with the endoscopic dual is annihilated by the quotient map. -/
def KillsIntersection (X : P.Difference) (E : EndoscopicDatum L α)
    (u : ComplexDual M →* ComplexGL L.n) : Prop := ∀ y, u y ∈ E.dual → dualMap X.q y = 1

variable [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]

theorem MatrixTorus.killsIntersection (T : X.MatrixTorus L)
    (hmax : ∀ g ∈ E.dual, (∀ x, g * T.fixed x = T.fixed x * g) → g ∈ T.fixed.range) :
    X.KillsIntersection E T.u := by
  intro y hy
  obtain ⟨x, he, hx⟩ := (T.fixed_range _).mp (hmax _ hy (fun t => (T.fixed_commute t y).symm))
  exact T.inj he ▸ hx

end Presentation.Difference

namespace NormalizingSection
variable {U : NormalizingSection E P.source} {n : RealWeil →* ComplexGL L.n}
  {b b' : Arrow.Y M M}

theorem Represents.coset (h : U.Represents n b) : CosetCoordinates E U.torus n b := by
  refine ⟨fun w => ?_, h.2⟩
  rw [h.1 w, inv_mul_cancel_left]; exact U.mem w

private theorem conjugate_back {g x : ComplexGL L.n} {w : RealWeil}
    (he : E.IsEquivalence E' x) (hg : (g, w) ∈ E'.group) : (x⁻¹ * g * x, w) ∈ E.group := by
  let t := ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) RealWeil x)
  have h := Subgroup.smul_mem_pointwise_smul (g, w) t⁻¹ E'.group hg
  have ht : t • E.group = E'.group := he.2.1
  rw [← ht, inv_smul_smul, show t⁻¹ = ConjAct.toConjAct (x⁻¹, (1 : RealWeil)) by
    unfold t; rw [← map_inv, ← map_inv]; rfl, ConjAct.toConjAct_smul] at h
  change (x⁻¹ * g * (x⁻¹)⁻¹, 1 * w * (1 : RealWeil)⁻¹) ∈ E.group at h
  simpa only [inv_one, inv_inv, one_mul, mul_one] using h

private theorem rearrange {G : Type} [CommGroup G] (x y z t : G) :
    x⁻¹ * (y⁻¹ * (z * t)) = z * (x⁻¹ * t) / y := by
  rw [div_eq_mul_inv, mul_comm y⁻¹ (z * t), ← mul_assoc, mul_left_comm x⁻¹ z t]

private theorem rearrange' {G : Type} [CommGroup G] (x y z : G) :
    z * (x / y) = x * (y⁻¹ * z) := by
  rw [div_eq_mul_inv, mul_comm z, mul_assoc]

private theorem cochain (h : U.Represents n b) (h' : CosetCoordinates E' U.torus n b')
    (x : ComplexDual M) (he : E.IsEquivalence E' (U.torus x)) (w : RealWeil) :
    U.torus (b.1 w * (x⁻¹ * P.source.dualAction w x) / b'.1 w) ∈ E.dual := by
  have hg := conjugate_back he (h'.1 w)
  have e : (U.torus x)⁻¹ * ((U.torus (b'.1 w))⁻¹ * n w) * U.torus x =
      U.torus (b.1 w * (x⁻¹ * P.source.dualAction w x) / b'.1 w) * U.c w := by
    rw [h.1 w, mul_assoc, mul_assoc, mul_assoc, U.action]
    simp only [← mul_assoc, ← map_inv, ← map_mul]
    apply congrArg (· * U.c w)
    apply congrArg U.torus
    exact rearrange x (b'.1 w) (b.1 w) (P.source.dualAction w x)
  rw [e] at hg
  have hm := E.group.mul_mem hg (E.group.inv_mem (U.mem w))
  change (_ * U.c w * (U.c w)⁻¹, w * w⁻¹) ∈ E.group at hm
  rw [mul_inv_cancel_right, mul_inv_cancel] at hm
  exact hm

private theorem point (h : U.Represents n b) (h' : CosetCoordinates E' U.torus n b')
    (x : ComplexDual M) (he : E.IsEquivalence E' (U.torus x)) :
    U.torus (b.2 * (x / dualMap U.θ x) / b'.2) ∈ center L.toMatrixLGroup := by
  obtain ⟨z, hz, heq⟩ := he.2.2
  have e : U.torus (b.2 * (x / dualMap U.θ x) / b'.2) = z := by
    apply mul_right_cancel (b := E'.s)
    rw [← heq, h'.2, ← mul_assoc, ← map_mul]
    erw [div_mul_cancel _ b'.2]
    rw [mul_assoc _ E.s, ← map_inv U.torus x, U.twist, map_inv (dualMap U.θ), h.2]
    simp only [← mul_assoc, ← map_inv, ← map_mul]
    apply congrArg (· * L.twist)
    apply congrArg U.torus
    exact rearrange' x (dualMap U.θ x) b.2
  exact e.symm ▸ hz

/-- Torus conjugacy changes the projection by the dual boundary of the projected conjugator.
The endoscopic representatives on the new side need not form a homomorphism. -/
theorem Represents.project_equivalent (h : U.Represents n b) (F : P.LiftMap N)
    (ha : ∀ m, (X.q m).val = m / U.θ m) (hk : X.KillsIntersection E U.torus)
    (hz : ∀ y, U.torus y ∈ center L.toMatrixLGroup → dualMap F.a y = 1)
    (h' : CosetCoordinates E' U.torus n b') (x : ComplexDual M) (he : E.IsEquivalence E' (U.torus x)) :
    X.project F b' = X.project F b * F.arrow.dual.boundary (dualMap X.q x) := by
  apply Prod.ext
  · funext w
    have e := hk _ (cochain h h' x he w)
    erw [map_div (dualMap X.q), div_eq_one, map_mul, map_mul, map_inv (dualMap X.q) x,
      P.source.dualAction_map P.relations X.q X.equivariant] at e
    exact e.symm
  have e := hz _ (point h h' x he)
  erw [map_div (dualMap F.a), div_eq_one, map_mul] at e
  have hd : dualMap F.a (x / dualMap U.θ x) = dualMap F.arrow.p (dualMap X.q x) := by
    apply MonoidHom.ext; intro q
    change x (q.comp F.a) / x ((q.comp F.a).comp U.θ) = x ((q.comp F.arrow.p).comp X.q)
    rw [← map_div]
    apply congrArg x
    apply MonoidHom.ext; intro m
    change q (F.a m) / q (F.a (U.θ m)) = q (F.a (X.q m).val)
    rw [ha, map_div, map_div]
  rw [hd] at e
  exact e.symm

end NormalizingSection
end Langlands.Endoscopy.GeometricTransfer.RealPhase
