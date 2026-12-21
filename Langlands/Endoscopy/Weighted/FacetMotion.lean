import Langlands.Endoscopy.Weighted.FacetBase
import Langlands.Endoscopy.Weighted.FacetReduction
import Langlands.Endoscopy.Weighted.GoodPrime
import Langlands.Endoscopy.Weighted.FacetNormalization
import Langlands.Endoscopy.Weighted.LeviHeight

/-! # Rational motion in a chart apartment -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u u'
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

namespace Chart

/-- The chart torus contains a maximal split torus over the ground field. -/
def MaxApartment (C : Chart R P) : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom T.toGrp.X.hom)
      (a : T.toGrp ⟶ C.G), IsMaximalSplitTorus a ∧
    ∀ s : GeometricLie.Points Ω T.toGrp, ∃ b, s ≫ a.hom.hom = C.point b

/-- Motion on the enlarged apartment. Central displacement is measured on
rational characters. The absolute Lie filtration records the root directions. -/
structure Carries (C : Chart R P) (v w : ToralPoint D ℚ) (g : rationalPoints C.G) : Prop where
  height (χ : rationalCharacters C.G) :
    valuationHeight C.G g χ = ((w - v) (LeviHeight.restrict C.p C.L χ) : ℚ)
  bounds (d : ℚ) (X : Additive (lieKernel C.G Ω)) :
    C.splitBound w d (adjoint C.G Ω
      (Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G g)) X) ↔
      C.splitBound v d X

variable {C : Chart R P} {v w z : ToralPoint D ℚ} {g h : rationalPoints C.G}

theorem carries_self_iff : C.Carries v v g ↔ C.Fixes v g := by
  constructor
  · exact fun H => ⟨AddMonoidHom.ext fun χ => by simpa using H.height χ, H.bounds⟩
  · exact fun H => ⟨fun χ => by simp [H.1], H.2⟩

theorem Carries.trans (hg : C.Carries v w g) (hh : C.Carries w z h) :
    C.Carries v z (h * g) where
  height χ := by
    have e : valuationHeight C.G (h * g) = valuationHeight C.G h + valuationHeight C.G g := by
      unfold valuationHeight
      rw [map_mul, toAdd_mul, AddMonoidHom.comp_add, neg_add, add_comm]
    rw [e, AddMonoidHom.add_apply, hg.height, hh.height, ← Rat.cast_add,
      ← LinearMap.add_apply, sub_add_sub_cancel]
  bounds d X := by
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply]
    exact (hh.bounds d _).trans (hg.bounds d X)

theorem Carries.symm (hg : C.Carries v w g) : C.Carries w v g⁻¹ where
  height χ := by
    have e : valuationHeight C.G g⁻¹ = -valuationHeight C.G g := by
      unfold valuationHeight
      rw [map_inv, toAdd_inv, AddMonoidHom.comp_neg]
    rw [e, AddMonoidHom.neg_apply, hg.height, ← Rat.cast_neg, ← LinearMap.neg_apply, neg_sub]
  bounds d X := by
    have he := hg.bounds d (adjoint C.G Ω
      (Lie.affineMap C.G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F C.G g⁻¹)) X)
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel] at he
    simpa using he.symm

/-- A single rational element acts on all grade quotients by the indicated maps. -/
structure GradedMotion (f : C.Coordinates) {t : Transport R k} (v w : ToralPoint D ℚ)
    (g : rationalPoints C.G) (τ : ∀ d, t.grade v d ≃+ t.grade w d) : Prop where
  carries : C.Carries v w g
  lattice (d : ℚ) (X : RationalLie.Space C.G) : g • X ∈ f.lattice w d ↔ X ∈ f.lattice v d
  leading (d : ℚ) (X : f.lattice v d) (a : t.grade v d) : f.leading v d X = a.val →
    f.leading w d ⟨g • X.val, (lattice d X.val).mpr X.property⟩ = (τ d a).val

end Chart

/-- For matching charts the orbit relation is common, and a move can be
realized with the same action in every degree in the two fields. -/
def FacetMotionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
    {C : Chart R P} {E : Chart R Q} (f : C.Coordinates) (b : E.Coordinates)
    {U : Set D.I} (W : Words U) (t : Transport R k),
    C.NormalizedBy W → E.NormalizedBy W → C.Realizes t → E.Realizes t →
  ∀ (v w : ToralPoint D ℚ), t.Position v → t.Position w →
    (∃ g, C.Carries v w g) →
    ∃ (τ : ∀ d, t.grade v d ≃+ t.grade w d) (g : rationalPoints C.G) (h : rationalPoints E.G),
      Chart.GradedMotion f v w g τ ∧ Chart.GradedMotion b v w h τ

end Langlands.Endoscopy.Weighted.Facet
