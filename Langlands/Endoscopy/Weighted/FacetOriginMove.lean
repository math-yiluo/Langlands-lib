import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetPairedMove
import Langlands.Endoscopy.Weighted.FacetSplitCharacter
import Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof

/-! # Moving a lattice between two shifts of an origin model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable OriginCoords
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k} {M : C.OriginModel S}
  {v w : ToralPoint D ℚ} {d : ℚ}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

open private Langlands.Endoscopy.Weighted.Facet.reduces_leading from
  Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof

namespace OriginMove

/-- A linear adjoint action that preserves the origin bound in both directions
at zero depth also preserves it in both directions at every rational depth. -/
theorem bounds_of_zero (C : Chart R P) (q : GeometricLie.Points K C.G)
    (h0 : ∀ X, C.splitBound 0 0 (adjoint C.G K q X) ↔ C.splitBound 0 0 X)
    (d : ℚ) (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 d (adjoint C.G K q X) ↔ C.splitBound 0 d X := by
  have hi (Y : Additive (lieKernel C.G K)) :
      adjoint C.G K q⁻¹ (adjoint C.G K q Y) = Y := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hi0 (Y : Additive (lieKernel C.G K)) (hY : C.splitBound 0 0 Y) :
      C.splitBound 0 0 (adjoint C.G K q⁻¹ Y) := by
    apply (h0 _).mp
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  refine ⟨fun h => ?_, C.splitBound_map_of_zero (adjoint C.G K q) (fun Y => (h0 Y).mpr)⟩
  have hx := C.splitBound_map_of_zero (adjoint C.G K q⁻¹) hi0 h
  rwa [hi] at hx

/-- The bound for a rational move between two apartments is the bound at the
origin for the geometric point obtained by shifting both ends. -/
theorem bounds_iff {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) (hj : C.Shift w j)
    (g : GeometricLie.Points K C.G) (n : rationalPoints C.G) :
    (∀ d X, (C.rechart g).splitBound w d (adjoint C.G K (geometricPoint C.G n) X) ↔
      C.splitBound v d X) ↔
    ∀ X, C.splitBound 0 0 (adjoint C.G K
      (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹) X) ↔ C.splitBound 0 0 X := by
  let q := C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹
  have e (d : ℚ) (X : Additive (lieKernel C.G K)) :
      (C.rechart g).splitBound w d (adjoint C.G K (geometricPoint C.G n) X) ↔
        C.splitBound 0 d (adjoint C.G K q (adjoint C.G K (C.point h) X)) := by
    rw [← Module.End.mul_apply, ← map_mul, C.rechart_bound, ← hj.splitBound_iff]
    dsimp [q]
    rw [inv_mul_cancel_right, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
  constructor
  · intro hb X
    let Y := adjoint C.G K (C.point h)⁻¹ X
    have hy : adjoint C.G K (C.point h) Y = X := by
      dsimp [Y]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have he := (e 0 Y).symm.trans ((hb 0 Y).trans (hh.splitBound_iff 0 Y).symm)
    rwa [hy] at he
  · intro h0 d X
    exact (e d X).trans ((bounds_of_zero C q h0 d _).trans (hh.splitBound_iff d X))

/-- Scaling after a shift gives the leading coefficients on the special fibre. -/
theorem reduces_leading {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.Shift v h) (hd : ¬ ringChar k ∣ d.den)
    (f : C.Coordinates) (X : f.lattice v d) :
    B.ReducesCoords (C.expand.symm ((B.power d hd)⁻¹ •
      adjoint C.G K (C.point h) (GeometricLie.extend K C.G X.val).val)) (f.leading v d X) :=
  Langlands.Endoscopy.Weighted.Facet.reduces_leading hh hd f X

/-- In the target apartment the factor `g` must be removed before the shift. -/
theorem reduces_target {j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {g : GeometricLie.Points K C.G} (hj : C.Shift w j) (hd : ¬ ringChar k ∣ d.den)
    (f' : (C.rechart g).Coordinates) (X : f'.lattice w d) :
    B.ReducesCoords (C.expand.symm ((B.power d hd)⁻¹ • adjoint C.G K (C.point j)
      (adjoint C.G K g⁻¹ (GeometricLie.extend K C.G X.val).val))) (f'.leading w d X) := by
  have he := reduces_leading (C := C.rechart g) (h := j) (v := w) hj hd f' X
  change B.ReducesCoords (C.expand.symm (adjoint C.G K g⁻¹ ((B.power d hd)⁻¹ •
    adjoint C.G K ((C.rechart g).point j) (GeometricLie.extend K C.G X.val).val))) _ at he
  rwa [C.rechart_point, map_smul, ← Module.End.mul_apply, ← map_mul, ← mul_assoc,
    inv_mul_cancel_left, map_mul, Module.End.mul_apply] at he

/-- A single section controls the leading action at every tame depth. -/
theorem leading_of_section {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {g : GeometricLie.Points K C.G} {n : rationalPoints C.G}
    (hh : C.Shift v h) (hj : C.Shift w j)
    (s : M.model.integralSections)
    (hs : M.model.integralPointMap s = sectionsEquiv C.G
      (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹))
    (hd : ¬ ringChar k ∣ d.den) (f : C.Coordinates) (f' : (C.rechart g).Coordinates)
    (X : f.lattice v d) (Y : f'.lattice w d) (he : n • X.val = Y.val) :
    S.expand (f'.leading w d Y) =
      adjoint S.G kbar (M.reduce s) (S.expand (f.leading v d X)) := by
  refine M.adjoint s _ _ _ (reduces_leading hh hd f X) ?_
  rw [hs, MulEquiv.symm_apply_apply, map_smul, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel_right, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
  have hy := reduces_target hj hd f' Y
  rw [← he, C.extend_smul] at hy
  exact hy

variable {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {E : Chart R Q} {N : E.OriginModel S}

local notation "K'" => SeparableClosure L

/-- Equality of the two reductions gives equality of the inverse leading
actions, with no dependence of the lifts on the depth or the vectors. -/
theorem inverse_leading {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {g : GeometricLie.Points K C.G} {n : rationalPoints C.G}
    (hh : C.Shift v h) (hj : C.Shift w j)
    {h' j' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'}
    (hh' : E.Shift v h') (hj' : E.Shift w j')
    {g' : GeometricLie.Points K' E.G} {n' : rationalPoints E.G}
    {s : M.model.integralSections} {s' : N.model.integralSections}
    (hs : M.model.integralPointMap s = sectionsEquiv C.G
      (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹))
    (hs' : N.model.integralPointMap s' = sectionsEquiv E.G
      (E.point j' * g'⁻¹ * geometricPoint E.G n' * (E.point h')⁻¹))
    (hz : M.reduce s = N.reduce s')
    (f : C.Coordinates) (b : E.Coordinates)
    (f' : (C.rechart g).Coordinates) (b' : (E.rechart g').Coordinates)
    (hd : ¬ ringChar k ∣ d.den)
    (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
    (hX : X ∈ f'.lattice w d) (hY : Y ∈ b'.lattice w d)
    (hX' : n⁻¹ • X ∈ f.lattice v d) (hY' : n'⁻¹ • Y ∈ b.lattice v d)
    (he : f'.leading w d ⟨X, hX⟩ = b'.leading w d ⟨Y, hY⟩) :
    f.leading v d ⟨n⁻¹ • X, hX'⟩ = b.leading v d ⟨n'⁻¹ • Y, hY'⟩ := by
  apply S.expand.injective
  apply adjoint_injective kbar (N.reduce s')
  have hx := leading_of_section (M := M) (g := g) (n := n) hh hj s hs hd f f' ⟨_, hX'⟩ ⟨_, hX⟩ (smul_inv_smul n X)
  have hy := leading_of_section (M := N) (g := g') (n := n') hh' hj' s' hs' hd b b' ⟨_, hY'⟩ ⟨_, hY⟩ (smul_inv_smul n' Y)
  rw [hz, he] at hx
  exact hx.symm.trans hy

end OriginMove
end Langlands.Endoscopy.Weighted.Facet
