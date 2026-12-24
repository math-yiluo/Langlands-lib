import Langlands.Endoscopy.Weighted.FacetOrbitTests

/-! # Residual actions on Lie quotients and invariant tests -/


noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie Classical

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q} {w : Words W} {t : Transport R k} {e N : ℕ}
  {v : ToralPoint D ℚ} {d : ℚ} {M : Residual t v} {f : C.Coordinates} {g : E.Coordinates}

namespace Compact

variable (U : Compact f M)

/-- The additive automorphism of the actual Lie quotient induced by a residual element. -/
def actQuotient (d : ℚ) (m : M.H) : f.GradeQuotient v d ≃+ f.GradeQuotient v d :=
  let q := f.quotient v d t (U.range_eq d)
  (q.trans (DistribMulAction.toAddEquiv _ m)).trans q.symm

theorem quotient_act (d : ℚ) (m : M.H) (x : f.GradeQuotient v d) :
    f.quotient v d t (U.range_eq d) (U.actQuotient d m x) =
      m • f.quotient v d t (U.range_eq d) x := by
  rw [actQuotient, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rfl

/-- The residual group acts additively, without choosing lifts to the compact subgroup. -/
@[instance_reducible] def quotientAction (d : ℚ) : DistribMulAction M.H (f.GradeQuotient v d) where
  smul m x := U.actQuotient d m x
  one_smul x := by
    apply (f.quotient v d t (U.range_eq d)).injective
    change f.quotient v d t _ (U.actQuotient d 1 x) = _
    rw [U.quotient_act, one_smul]
  mul_smul a b x := by
    apply (f.quotient v d t (U.range_eq d)).injective
    change f.quotient v d t _ (U.actQuotient d (a * b) x) =
      f.quotient v d t _ (U.actQuotient d a (U.actQuotient d b x))
    rw [U.quotient_act, U.quotient_act, U.quotient_act, mul_smul]
  smul_zero m := (U.actQuotient d m).map_zero
  smul_add m x y := (U.actQuotient d m).map_add x y

/-- On representatives the action is induced by the rational adjoint action. -/
theorem actQuotient_red_mk (d : ℚ) (a : U.K) (x : f.lattice v d) :
    U.actQuotient d (U.red a) (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (⟨a.val • x.val, U.stable d a x⟩ : f.lattice v d) := by
  apply (f.quotient v d t (U.range_eq d)).injective
  rw [U.quotient_act]
  exact (U.equivariant d a x).symm

variable (hc : C.Realizes t) (hv : t.Position v) (φ : t.grade v d → ℂ)

/-- Pulling back by a compact element corresponds to pulling the finite test
back by its reduction, also off the lattice. -/
theorem inflate_smul (a : U.K) (x : RationalLie.Space C.G) :
    hc.inflate f hv φ (a.val • x) = hc.inflate f hv (fun z => φ (U.red a • z)) x := by
  by_cases hx : x ∈ f.lattice v d
  · have hax := U.stable d a ⟨x, hx⟩
    rw [Chart.Realizes.inflate, Chart.Realizes.inflate, dite_eq_left hax, dite_eq_left hx]
    exact congrArg φ (U.equivariant d a ⟨x, hx⟩)
  · have hax : a.val • x ∉ f.lattice v d := by
      intro h
      have hi := U.stable d a⁻¹ ⟨a.val • x, h⟩
      change a.val⁻¹ • a.val • x ∈ f.lattice v d at hi
      exact hx (by simpa only [inv_smul_smul] using hi)
    simp only [Chart.Realizes.inflate, dite_eq_right hax, dite_eq_right hx]

/-- Invariance of the inflated test is detected on the finite grade. -/
theorem inflate_invariant_iff :
    (∀ (a : U.K) x, hc.inflate f hv φ (a.val • x) = hc.inflate f hv φ x) ↔
      ∀ (m : M.H) z, φ (m • z) = φ z := by
  constructor
  · intro h m z
    obtain ⟨a, rfl⟩ := U.onto m
    obtain ⟨X, rfl⟩ := f.reduce_surjective v d t (U.range_eq d) z
    have he := h a X.val
    rw [U.inflate_smul hc hv φ, Chart.Realizes.inflate, Chart.Realizes.inflate,
      dite_eq_left X.property, dite_eq_left X.property] at he
    exact he
  · intro h a x
    rw [U.inflate_smul hc hv φ, show (fun z => φ (U.red a • z)) = φ from funext (h _)]

end Compact

namespace CommonModel

variable (U : CommonModel f g t v) (hc : C.Realizes t) (he : E.Realizes t) (hv : t.Position v)

/-- Equivariance of the intrinsic comparison on arbitrary quotient classes. -/
theorem compare_actQuotient (d : ℚ) (m : U.M.H) (x : f.GradeQuotient v d) :
    hc.compare d he hv f g (U.left.actQuotient d m x) =
      U.right.actQuotient d m (hc.compare d he hv f g x) := by
  apply (g.quotient v d t (U.right.range_eq d)).injective
  rw [U.right.quotient_act]
  unfold Chart.Realizes.compare Chart.Realizes.gradeEquiv
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  exact U.left.quotient_act d m x

/-- A single lift works at every depth in a simultaneous compact orbit. -/
theorem compare_orbit_iff (X Y : ∀ d, f.GradeQuotient v d) :
    (∃ a : U.left.K, ∀ d, U.left.actQuotient d (U.left.red a) (X d) = Y d) ↔
    (∃ b : U.right.K, ∀ d, U.right.actQuotient d (U.right.red b)
      (hc.compare d he hv f g (X d)) = hc.compare d he hv f g (Y d)) := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb⟩ := U.right.onto (U.left.red a)
    refine ⟨b, fun d => ?_⟩
    rw [hb, ← U.compare_actQuotient hc he hv, ha]
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha⟩ := U.left.onto (U.right.red b)
    refine ⟨a, fun d => (hc.compare d he hv f g).injective ?_⟩
    rw [ha, U.compare_actQuotient hc he hv, hb]

/-- The two compact subgroups detect the same invariant tests. -/
theorem invariant_iff (φ : t.grade v d → ℂ) :
    (∀ (a : U.left.K) x, hc.inflate f hv φ (a.val • x) = hc.inflate f hv φ x) ↔
      ∀ (b : U.right.K) y, he.inflate g hv φ (b.val • y) = he.inflate g hv φ y :=
  (U.left.inflate_invariant_iff hc hv φ).trans (U.right.inflate_invariant_iff he hv φ).symm

end CommonModel
end Langlands.Endoscopy.Weighted.Facet
