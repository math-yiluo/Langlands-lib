import Langlands.Endoscopy.GeometricTransfer.KArrowPairing

/-! # Real representatives of torus hypercycles -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open Langlands.Weil.Archimedean Principal SimultaneousTransfer
local notation "σ" => conjugation
local notation "ω" => RealWeil.j
variable {M N : Type} [CommGroup M] [CommGroup N]

theorem signPoint_div (q r : ZForm M) : signPoint (q / r) = signPoint q / signPoint r :=
  MonoidHom.ext fun m => map_div (zPower (-1 : ℂˣ)) (q m) (r m)

theorem signPoint_inv (q : ZForm M) : (signPoint q)⁻¹ = signPoint q := by
  apply MonoidHom.ext
  intro m
  change ((-1 : ℂˣ) ^ (q m).toAdd)⁻¹ = (-1 : ℂˣ) ^ (q m).toAdd
  rw [← inv_zpow, inv_neg, inv_one]

theorem signPoint_comp (q : ZForm M) (p : N →* M) :
    (signPoint q).comp p = signPoint (q.comp p) := rfl

theorem signPoint_action (C : Characters M) (q : ZForm M) :
    C.points σ (signPoint q) = signPoint (q.comp C.τ) := by
  apply MonoidHom.ext
  intro m
  rw [C.points_apply]
  change bar ((-1 : ℂˣ) ^ (q (C.τ m)).toAdd) = (-1 : ℂˣ) ^ (q (C.τ m)).toAdd
  have e : bar (-1) = -1 := by
    apply Units.ext
    change starRingEnd ℂ (-1) = -1
    rw [map_neg, map_one]
  rw [map_zpow, e]

namespace Arrow
variable (P : Arrow M N)

/-- A real hypercycle with coefficient `l` in degree zero, `-t` at `j`, and
complex-unit terms encoded by the point `v` on `N`. -/
structure Hypercycle where
  l : ZForm M
  t : ZForm N
  v : N →* ℂˣ
  anti : l.comp P.source.τ = l⁻¹
  compatibility : l.comp P.p = t / t.comp P.target.τ

variable {P} {x : X M N} {y : Y M N}

namespace Hypercycle
variable (H : P.Hypercycle)

/-- The value at conjugation of the image under the fundamental cocycle. -/
def odd := signPoint H.l

/-- The degree-one image using the section of the real Weil group with odd value `j`. -/
def point := signPoint (H.t.comp P.target.τ) * (H.v * P.target.points σ H.v)

/-- Agreement with the geometric cycle up to a change of representative. -/
def Represents (x : X M N) : Prop :=
  ∃ a : M →* ℂˣ, (x * P.geometric.boundary a).1 σ = H.odd ∧
    (x * P.geometric.boundary a).2 = H.point

/-- The evaluation on the terms at `j` and the complex units. -/
def eval [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)] (hy : P.dual.IsCycle y) : ℂˣ :=
  y.2 H.l * y.1 ω H.t * contract (restrict hy) H.v

end Hypercycle

namespace Logs
variable (s : P.Logs x)

def hypercycle : P.Hypercycle := ⟨s.l, s.t, s.v, s.anti, s.compatible⟩

private theorem fixed_sign : P.source.points σ (signPoint s.l) = signPoint s.l := by
  rw [signPoint_action, s.anti]
  refine Eq.trans ?_ (signPoint_inv s.l)
  exact MonoidHom.ext fun m => map_inv (zPower (-1 : ℂˣ)) (s.l m)

private theorem odd_eq {G : Type} [CommGroup G] (a b c : G) (h : a * b = c) :
    a * a * ((a * c)⁻¹ * (b * c)) = c := by
  rw [mul_inv, mul_mul_mul_comm a⁻¹, inv_mul_cancel, mul_one, ← mul_assoc, mul_inv_cancel_right, h]

private theorem point_eq {G : Type} [CommGroup G] (a b c d e : G) (h : a * b / c = d)
    (hd : d⁻¹ = d) (he : e⁻¹ = e) : b * b * (a * (d / e)) = e * (b * c) := by
  have h' : a * b = d * c := (div_eq_iff_eq_mul).mp h
  have hd' : d * d = 1 := by simpa only [hd] using inv_mul_cancel d
  rw [div_eq_mul_inv, he, ← mul_assoc, ← mul_assoc, mul_assoc b b a, mul_comm b a, h']
  calc
    _ = e * (b * ((d * d) * c)) := by ac_rfl
    _ = _ := by rw [hd', one_mul]

set_option backward.isDefEq.respectTransparency false in
theorem represents (hx : P.geometric.IsCycle x) : s.hypercycle.Represents x := by
  refine ⟨s.u * signPoint s.l, ?_, ?_⟩
  · change x.1 σ * ((s.u * signPoint s.l)⁻¹ * P.source.points σ (s.u * signPoint s.l)) =
      signPoint s.l
    rw [map_mul, s.fixed_sign, ← s.u_sq]
    exact odd_eq s.u (P.source.points σ s.u) (signPoint s.l) (s.u_norm hx)
  · change x.2 * (s.u.comp P.p * (signPoint s.l).comp P.p) =
      signPoint (s.t.comp P.target.τ) * (s.v * P.target.points σ s.v)
    rw [signPoint_comp, s.compatible, signPoint_div, ← s.v_sq]
    exact point_eq (s.u.comp P.p) s.v (P.target.points σ s.v) (signPoint s.t)
      (signPoint (s.t.comp P.target.τ)) (s.v_relation hx) (signPoint_inv _) (signPoint_inv _)

end Logs

theorem exists_hypercycle [Module.Free ℤ (Additive M)] [Module.Finite ℤ (Additive M)]
    [Module.Free ℤ (Additive N)] [Module.Finite ℤ (Additive N)] (hx : P.geometric.IsCycle x) :
    ∃ H : P.Hypercycle, H.Represents x ∧
      ∀ {y : Y M N} (hy : P.dual.IsCycle y), P.pairing.pair x y = H.eval hy := by
  obtain ⟨s⟩ := logs_nonempty hx
  exact ⟨s.hypercycle, s.represents hx, fun hy => P.value_eq s hx hy⟩

end Arrow
end Langlands.Endoscopy.GeometricTransfer.RealPhase
