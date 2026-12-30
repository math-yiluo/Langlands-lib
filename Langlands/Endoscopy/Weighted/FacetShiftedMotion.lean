import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusCoords
import Langlands.Endoscopy.Weighted.FacetHyperspecialFixer
import Langlands.Endoscopy.Weighted.FacetLeviInclusion
import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.FacetGradeRestriction
import Langlands.Endoscopy.Weighted.FacetInheritedTop

/-! # Motion between two shifted origins and its action on leading terms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R T : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k

/-- After shifting the source and target to the origin, the point gives an
integral section with prescribed reduction in the split chart. -/
def ReducesMotion (C : Chart R P) (S : SplitChart R k) (v w : ToralPoint D ℚ)
    (g : rationalPoints C.G) (z : GeometricLie.Points kbar S.G) : Prop :=
  ∃ (M : C.OriginModel S) (a b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (s : M.model.integralSections),
    C.Shift v a ∧ C.Shift w b ∧
    (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
      C.point b * geometricPoint C.G g * (C.point a)⁻¹ ∧ M.reduce s = z

variable {C : Chart R P} {S : SplitChart R k} {v w : ToralPoint D ℚ}
  {g : rationalPoints C.G} {z : GeometricLie.Points (AlgebraicClosure k) S.G}

namespace ReducesMotion

/-- Inverting the integral section interchanges the two shifts. -/
theorem inv (h : C.ReducesMotion S v w g z) : C.ReducesMotion S w v g⁻¹ z⁻¹ := by
  obtain ⟨M, a, b, s, ha, hb, hs, rfl⟩ := h
  exact ⟨M, b, a, s⁻¹, hb, ha, by rw [map_inv, map_inv, hs, mul_inv_rev, mul_inv_rev,
    inv_inv, map_inv, mul_assoc], map_inv _ _⟩

private theorem bound (h : C.ReducesMotion S v w g z) {d : ℚ}
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) :
    C.splitBound w d (C.geometricAdjoint g X) := by
  obtain ⟨M, a, b, s, ha, hb, hs, -⟩ := h
  have h₀ := ((M.mem_integralPoints (M.model.integralPointMap s)).mp ⟨s, rfl⟩).2
  rw [hs] at h₀
  have hd := C.splitBound_map_of_zero
    (adjoint C.G K (C.point b * geometricPoint C.G g * (C.point a)⁻¹))
    (fun Y => (h₀ Y).mpr) ((ha.splitBound_iff d X).mpr hX)
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply] at hd
  exact (hb.splitBound_iff d _).mp hd

/-- Integrality at the shifted origins identifies the entire geometric filtrations. -/
theorem bounds (h : C.ReducesMotion S v w g z) (d : ℚ) (X : Additive (lieKernel C.G K)) :
    C.splitBound w d (C.geometricAdjoint g X) ↔ C.splitBound v d X := by
  refine ⟨fun hX => ?_, h.bound⟩
  have he := h.inv.bound hX
  rwa [C.geometricAdjoint_inv_apply] at he

/-- Heights of rational characters supply the central displacement. -/
theorem carries (h : C.ReducesMotion S v w g z)
    (hh : ∀ χ, valuationHeight C.G g χ = ((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ)) :
    C.Carries v w g := ⟨hh, h.bounds⟩

end ReducesMotion

variable {L : Chart T P} {e : T ⊆ R} {j : L.G ⟶ C.G}
  {a : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F)} {d : ℚ}

/-- At a depth outside the tame value group, every leading term vanishes if
the ambient shift exists. -/
theorem Shift.leading_zero (ha : C.Shift v a) (e : T ⊆ R)
    (hd : ringChar k ∣ d.den) (f : L.Coordinates) (X : f.lattice v d) :
    f.leading v d X = 0 := by
  refine Prod.ext (LinearMap.ext fun χ => P.reduce_of_untame d hd (f.toralPiece v d X χ))
    (funext fun t => ?_)
  refine P.reduce_of_untame (rootDepth v d t) ?_ ⟨(f.coords X.val).2 t, X.property.2 t⟩
  by_contra ht
  obtain ⟨ht', -⟩ := ha (Set.inclusion e t)
  have he := not_dvd_den_add ht ht'
  change ¬ ringChar k ∣ (rootDepth v d t + v (D.datum.root t)).den at he
  rw [rootDepth, sub_add_cancel] at he
  exact he hd

/-- The shift contributes the missing power in each retained root coordinate.
After scaling by the inverse depth power, the reduction in the ambient chart
is the inner leading term extended by zero. -/
theorem Shift.reduces_mapped (ha : C.Shift v a) (hj : C.Restricts L e j)
    (hd : ¬ ringChar k ∣ d.den) (f : L.Coordinates) (X : f.lattice v d) :
    B.ReducesCoords (C.expand.symm ((B.power d hd)⁻¹ • adjoint C.G K (C.point a)
      (Lie.targetMapLinear j K (GeometricLie.extend K L.G X.val).val)))
      ((f.leading v d X).1, insertRoots e (f.leading v d X).2) := by
  rw [← f.spec, hj.expand, C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply]
  constructor
  · intro χ
    change B.ReducesTo ((B.power d hd)⁻¹ * (f.toralPiece v d X χ).val.val) _
    rw [← div_eq_inv_mul]
    exact OriginCoords.reduces_normalized P hd (f.toralPiece v d X χ)
  · intro t
    by_cases ht : t.val ∈ T
    · let i : T := ⟨t.val, ht⟩
      obtain ⟨hs, he⟩ := ha t
      have hu : ¬ ringChar k ∣ (rootDepth v d t).den := by
        rw [rootDepth, sub_eq_add_neg]
        exact not_dvd_den_add hd (by simpa using hs)
      have hp : B.power d hd = B.power (v (D.datum.root t)) hs * B.power (rootDepth v d t) hu := by
        rw [← B.power_add hs hu]
        congr 1
        exact (add_sub_cancel _ _).symm
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, insertRoots, ht, ↓reduceDIte]
      rw [he, hp, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ (B.power_ne_zero _ hs),
        ← div_eq_inv_mul]
      exact OriginCoords.reduces_normalized P hu ⟨(f.coords X.val).2 i, X.property.2 i⟩
    · simp only [Prod.smul_snd, Pi.smul_apply, insertRoots, ht, ↓reduceDIte, mul_zero, smul_zero]
      exact ⟨zero_mem _, map_zero B.integerResidue⟩

namespace ReducesMotion

variable {m : rationalPoints L.G}

/-- The adjoint action of the reduction computes the leading term of the
translated vector, in ambient residue coordinates. -/
theorem adjoint_restrict (h : C.ReducesMotion S v w (rationalPoints.map j m) z)
    (hj : C.Restricts L e j) (f : L.Coordinates) (d : ℚ) (X : RationalLie.Space L.G)
    (hX : X ∈ f.lattice v d) (hX' : m • X ∈ f.lattice w d) :
    S.expand ((f.leading w d ⟨m • X, hX'⟩).1, insertRoots e (f.leading w d ⟨m • X, hX'⟩).2) =
      adjoint S.G kbar z
        (S.expand ((f.leading v d ⟨X, hX⟩).1, insertRoots e (f.leading v d ⟨X, hX⟩).2)) := by
  obtain ⟨M, a, b, s, ha, hb, hs, rfl⟩ := h
  by_cases hd : ringChar k ∣ d.den
  · rw [ha.leading_zero e hd, hb.leading_zero e hd]
    have h0 : insertRoots e (0 : T → kbar) = 0 := by
      funext i
      simp [insertRoots]
    simp only [Prod.fst_zero, Prod.snd_zero, h0, Prod.mk_zero_zero, map_zero]
  refine M.adjoint s _ _ _ (ha.reduces_mapped hj hd f ⟨X, hX⟩) ?_
  rw [hs, map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply]
  have hy := hb.reduces_mapped hj hd f ⟨m • X, hX'⟩
  dsimp only at hy
  rw [L.extend_smul, targetMapLinear_geometricAdjoint] at hy
  exact hy

/-- With no restriction, reduction intertwines the two adjoint actions at every depth. -/
theorem adjoint_leading (h : C.ReducesMotion S v w g z)
    (f : C.Coordinates) (d : ℚ) (X : RationalLie.Space C.G)
    (hX : X ∈ f.lattice v d) (hX' : g • X ∈ f.lattice w d) :
    S.expand (f.leading w d ⟨g • X, hX'⟩) =
      adjoint S.G kbar z (S.expand (f.leading v d ⟨X, hX⟩)) := by
  have hid : C.ReducesMotion S v w (rationalPoints.map (𝟙 C.G) g) z := by
    rwa [rationalPoints_map_id]
  simpa only [insertRoots_refl, Prod.mk.eta] using
    hid.adjoint_restrict (Restricts.refl C) f d X hX hX'

variable {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'}
  {P' : TameGrading B'} {E : Chart R P'} {L' : Chart T P'} {j' : L'.G ⟶ E.G}
  {g' : rationalPoints E.G} {m' : rationalPoints L'.G}

/-- A common reduction in the ambient chart suffices to compare the two
subgroup actions on leading terms. -/
theorem leading_eq_restrict (h : C.ReducesMotion S v w (rationalPoints.map j m) z)
    (h' : E.ReducesMotion S v w (rationalPoints.map j' m') z)
    (hj : C.Restricts L e j) (hj' : E.Restricts L' e j')
    (f : L.Coordinates) (b : L'.Coordinates) (d : ℚ)
    (X : RationalLie.Space L.G) (Y : RationalLie.Space L'.G)
    (hX : X ∈ f.lattice v d) (hY : Y ∈ b.lattice v d)
    (hX' : m • X ∈ f.lattice w d) (hY' : m' • Y ∈ b.lattice w d)
    (he : f.leading v d ⟨X, hX⟩ = b.leading v d ⟨Y, hY⟩) :
    f.leading w d ⟨m • X, hX'⟩ = b.leading w d ⟨m' • Y, hY'⟩ := by
  have h₁ := h.adjoint_restrict hj f d X hX hX'
  rw [he, ← h'.adjoint_restrict hj' b d Y hY hY'] at h₁
  have h₂ := S.expand.injective h₁
  have hf := congrArg Prod.fst h₂
  refine Prod.ext hf (funext fun i => ?_)
  simpa only [insertRoots_inclusion] using congrFun (congrArg Prod.snd h₂) (Set.inclusion e i)

/-- Points with a common shifted reduction act alike on equal leading terms. -/
theorem leading_eq (h : C.ReducesMotion S v w g z) (h' : E.ReducesMotion S v w g' z)
    (f : C.Coordinates) (b : E.Coordinates) (d : ℚ)
    (X : RationalLie.Space C.G) (Y : RationalLie.Space E.G)
    (hX : X ∈ f.lattice v d) (hY : Y ∈ b.lattice v d)
    (hX' : g • X ∈ f.lattice w d) (hY' : g' • Y ∈ b.lattice w d)
    (he : f.leading v d ⟨X, hX⟩ = b.leading v d ⟨Y, hY⟩) :
    f.leading w d ⟨g • X, hX'⟩ = b.leading w d ⟨g' • Y, hY'⟩ := by
  apply S.expand.injective
  rw [h.adjoint_leading f d X hX hX', h'.adjoint_leading b d Y hY hY', he]

end ReducesMotion
end Langlands.Endoscopy.Weighted.Facet.Chart
