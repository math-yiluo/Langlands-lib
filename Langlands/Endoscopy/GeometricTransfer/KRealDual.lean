import Langlands.Endoscopy.GeometricTransfer.KRealCycles
import Langlands.Endoscopy.Weighted.DescendedTorusPairing
import Langlands.Endoscopy.Data.SL2NormOneDual
import Langlands.Endoscopy.MW.Triplet
import Langlands.Stabilization.Elliptic.RealTorusPairing

/-! # Real torus characters on the two complexes of transfer -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
namespace Langlands.Endoscopy.GeometricTransfer.RealCycles
open Langlands.GroupScheme Langlands.Weil.Archimedean Principal LocalDuality Weighted
open Langlands.Stabilization.Elliptic RealSign LocalTorusComparison
open SimultaneousTransfer

local notation "L" => AlgebraicClosure ℝ
local notation "GalR" => GaloisSide ℝ

theorem weil_surjective : Function.Surjective MW.realWeilProjection := by
  let : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩
  let e := (IsAlgClosure.equiv ℝ ℂ L).autCongr
  exact e.surjective.comp RealWeil.toGalois_surjective

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))
local notation "ρ" => (torusAction ℝ L T)
local notation "Tdual" => (geometricDual ℝ L T)
local notation "TA" => (affinePoints T.toGrp (CommAlgCat.of ℝ L))

/-- The action on the dual torus via the chosen real Weil projection. -/
def action : torusActions RealWeil Tdual :=
  Data.SL2EllipticTorus.latticeDualAction ρ MW.realWeilProjection.toMonoidHom

theorem fixed (s : Tdual) : (∀ w, action T w s = s) ↔ s ∈ fixedDual ρ := by
  constructor
  · intro h σ x
    obtain ⟨w, hw⟩ := weil_surjective σ⁻¹
    have he := DFunLike.congr_fun (h w) (ofAdd x)
    change s (ofAdd ((ρ) (MW.realWeilProjection w)⁻¹ x)) = _ at he
    rw [hw, inv_inv] at he
    exact he
  · intro h w
    exact MonoidHom.ext fun x => h (MW.realWeilProjection w)⁻¹ x.toAdd

/-- Evaluation of a fixed dual point on real first cohomology by the sign pairing. -/
def tate (hT : IsTorus T.toGrp) : fixedDual ρ →* TorusH1 ℝ L T →* ℂˣ := by
  have := (split_closure T hT).finite_cocharacterLattice
  have := (componentDuality ρ).2.1
  exact (transpose (RealSign.pairing ℝ T (RingEquiv.refl ℝ) hT)).toMonoidHom.comp (component ρ)

variable (hT : IsTorus T.toGrp)

theorem tate_apply (s : fixedDual ρ) (y : TorusH1 ℝ L T) :
    tate T hT s y = RealSign.pairing ℝ T (RingEquiv.refl ℝ) hT y (component ρ s) := rfl

theorem tate_surjective : Function.Surjective (tate T hT) := by
  have := (split_closure T hT).finite_cocharacterLattice
  have := (componentDuality ρ).2.1
  exact (transpose (RealSign.pairing ℝ T (RingEquiv.refl ℝ) hT)).surjective.comp
    (QuotientGroup.mk'_surjective _)

theorem tate_detect (y : TorusH1 ℝ L T) (hy : y ≠ 1) : ∃ s : fixedDual ρ, tate T hT s y = -1 := by
  by_contra! h
  apply hy
  apply (RealSign.pairing ℝ T (RingEquiv.refl ℝ) hT).injective
  rw [map_one]
  apply MonoidHom.ext
  intro c
  obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective _ c
  change tate T hT s y = 1
  have hs : (tate T hT s y : ℂ) ^ 2 = 1 := by
    rw [pow_two, ← Units.val_mul, ← map_mul, KFrame.real_h1, map_one, Units.val_one]
  exact Units.ext ((sq_eq_one_iff.mp hs).resolve_right (fun e => h s (Units.ext e)))

/-- The sign pairing on cycles of `[T → 1]` and `[1 → Tdual]`. -/
def torusPairing : TorusComplex.Pairing (torusClasses GalR TA)
    (TorusComplex.points (Γ := RealWeil) (B' := Tdual) (action T)) :=
  ClassPairing.pairing (Γ := GalR) (A := TA) (W := RealWeil) (B := Tdual) (a := action T)
    (S := fixedDual ρ) (fun s => (fixed T s).mp) (tate T hT)

/-- A variation projects to a fixed dual point by a quotient adjoint to the
inclusion of the transporter coefficients with respect to the sign pairing. -/
def Projects (D : Variation TA) (s : fixedDual ρ) : Prop :=
  ∃ (q : D.Ud →* Tdual) (he : ∀ w u, q (D.Y.act₁ w u) = action T w (q u))
    (hd : ∀ u, q (D.Y.d u) = 1),
    TorusComplex.Natural D.j.classMap (TorusComplex.projection (B' := Tdual) D.Y (action T) q he hd)
      (torusPairing T hT) D.pairing ∧ s.val = q D.z.2

theorem Projects.character {D : Variation TA} {s : fixedDual ρ} (h : Projects T hT D s) :
    D.character = tate T hT s := by
  obtain ⟨q, he, hd, hn, hs⟩ := h
  exact ClassPairing.restrict (Γ := GalR) (A := TA) (W := RealWeil) (B := Tdual) (a := action T)
    (S := fixedDual ρ) (C := D.X) (D := D.Y) (z := D.z)
    (fun s => (fixed T s).mp) (tate T hT) D.j D.pairing q he hd hn D.cycle s hs

end Langlands.Endoscopy.GeometricTransfer.RealCycles
