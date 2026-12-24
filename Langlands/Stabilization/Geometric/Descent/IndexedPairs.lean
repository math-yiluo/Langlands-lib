import Langlands.Stabilization.Geometric.Descent.JordanFactor
import Langlands.Stabilization.Geometric.Descent.UnipotentIndices
import Langlands.Stabilization.Geometric.Descent.JordanPart

/-! # Rational Jordan pairs indexed by unipotent classes on the descendant -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {i : G.Index} {l : H.Index}
    {s : (G.component i).points} {S : Finset (Place F)}

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l) (hc : RationalComponentRatioStatement.{u})

include hc in
theorem commutes (x : (H.component l).points) : Commute s (rationalPoints.map E.inclusion x) := by
  have ht : toUnit (𝟙_ (Over (Spec (CommRingCat.of F)))) = 𝟙 _ := toUnit_unique _ _
  have h := E.inclusion_range_le hc (𝟙_ _)
    (show rationalPoints.map E.inclusion x ∈ (SubgroupFunctor.range E.inclusion).carrier _ from
      ⟨x, rfl⟩)
  rw [mem_pointCentralizer, ht, Category.id_comp] at h
  exact h.symm

/-- Multiplication by the fixed lift identifies rational unipotent points of
the descendant with rational pairs having this semisimple part. -/
def pairEquiv (hc : RationalComponentRatioStatement.{u}) (hs : (G.component i).Semisimple s) :
    {x : (H.component l).points // (H.component l).Unipotent x} ≃ RationalPair G i s where
  toFun x := ⟨s * rationalPoints.map E.inclusion x.val, hs, _, x.property.map E.inclusion,
    E.commutes hc x.val, rfl⟩
  invFun p := ⟨E.factor p, E.unipotent_factor p⟩
  left_inv x := Subtype.ext ((E.factor_eq_iff _ x.val).mpr rfl)
  right_inv p := by
    have h := (E.factor_eq_iff p (E.factor p)).mp rfl
    exact (show Function.Injective (RationalPair.element (G := G) (i := i) (s := s)) by
      rintro ⟨x, _⟩ ⟨y, _⟩ (h : x = y); subst y; rfl) h.symm

end GlobalDescendant

namespace InvariantTerm

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} (X : InvariantTerm.{u,v,w,r} A e) (hc : RationalComponentRatioStatement.{u})

/-- The Jordan product at a chosen rational representative of an index. -/
def pairAt (hc : RationalComponentRatioStatement.{u}) (b : ↥(UnipotentIndices X.H S X.l)) :
    RationalPair G X.i X.s := X.E.pairEquiv hc X.semisimple
      ⟨UnipotentIndices.rep b, UnipotentIndices.unipotent b⟩

theorem unipotentAt_factor (p : RationalPair G X.i X.s) :
    p.unipotentAt S = X.d.inclusion (X.H.rationalAt S X.l (X.E.factor p)) := by
  rw [RationalPair.unipotentAt, (X.E.factor_eq_iff p _).mp rfl, inv_mul_cancel_left,
    X.E.inclusion_rationalAt X.localizes]

theorem conjugateBy_pairAt_iff (p : RationalPair G X.i X.s) (b : ↥(UnipotentIndices X.H S X.l)) :
    p.ConjugateBy S 1 (X.pairAt hc b) ↔ IsConj (X.H.rationalAt S X.l (X.E.factor p))
      (X.H.rationalAt S X.l (UnipotentIndices.rep b)) := by
  have hb : X.E.factor (X.pairAt hc b) = UnipotentIndices.rep b :=
    (X.E.factor_eq_iff _ _).mpr rfl
  simp only [RationalPair.ConjugateBy, map_one, mul_one, X.unipotentAt_factor, hb,
    X.d.inNeutral_iff hc, isConj_iff]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, h⟩
    refine ⟨k, X.d.inclusion_injective ?_⟩
    simpa only [MulAut.conj_apply, map_mul, map_inv] using h
  · rintro ⟨k, hk⟩
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg X.d.inclusion hk

theorem existsUnique_pairAt (p : RationalPair G X.i X.s) :
    ∃! b, p.ConjugateBy S 1 (X.pairAt hc b) := by
  obtain ⟨b, hb⟩ := UnipotentIndices.covers (S := S) (X.E.unipotent_factor p)
  refine ⟨b, (X.conjugateBy_pairAt_iff hc p b).mpr hb, fun c h => ?_⟩
  exact (UnipotentIndices.eq_iff c b).mpr
    (((X.conjugateBy_pairAt_iff hc p c).mp h).symm.trans hb)

end InvariantTerm

end Langlands.Stabilization.Geometric.Descent
