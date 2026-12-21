import Langlands.Endoscopy.Weighted.FacetInheritedParabolic
import Langlands.Endoscopy.Weighted.FacetHeightMass
import Langlands.Endoscopy.Weighted.HeightSplitting
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # Splitting the actual hull weight along a rational parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Langlands.Ngo.Nonstandard GMFamily
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie RealInnerProductSpace

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Transport

variable (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

theorem flat_anti {A B : Set D.I} (h : A ⊆ B) : t.flat e B ≤ t.flat e A := by
  intro z hz
  refine ⟨?_, hz.2⟩
  rintro _ ⟨a, ha, rfl⟩
  exact hz.1 _ ⟨a, h ha, rfl⟩

/-- The central flat as a subspace of the fixed apartment. -/
def inside (S : Set D.I) : Submodule ℝ (t.flat e ∅) :=
  (t.flat e S).comap (t.flat e ∅).subtype

def intoInside (h : S ⊆ T) (z : t.flat e T) : t.inside e S :=
  ⟨⟨z.val, t.flat_anti e (Set.empty_subset T) z.property⟩, t.flat_anti e h z.property⟩

variable [FiniteDimensional ℝ V]

/-- Dual vector of the restriction of an absolute root to the fixed apartment. -/
def rootVector (i : D.I) : t.flat e ∅ :=
  let f : (t.flat e ∅) →ₗ[ℝ] ℝ :=
    { toFun := fun z => e z.val (ratMap D.X (D.datum.root i))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  (InnerProductSpace.toDual ℝ (t.flat e ∅)).symm f.toContinuousLinearMap

theorem inner_rootVector (i : D.I) (z : t.flat e ∅) :
    ⟪t.rootVector e i, z⟫ = e z.val (ratMap D.X (D.datum.root i)) :=
  InnerProductSpace.toDual_symm_apply

/-- Discard the zero restrictions, including the roots of the minimal Levi. -/
def rootVectors (S : Set D.I) : Finset (t.flat e ∅) := by
  classical
  exact ((Set.toFinite S).toFinset.image (t.rootVector e)).erase 0

theorem mem_rootVectors {z : t.flat e ∅} :
    z ∈ t.rootVectors e S ↔ z ≠ 0 ∧ ∃ i ∈ S, t.rootVector e i = z := by
  classical
  simp [rootVectors]

theorem centralSpace_rootVectors (S : Set D.I) :
    centralSpace (t.rootVectors e S) = t.inside e S := by
  ext z
  rw [mem_centralSpace_iff]
  constructor
  · intro hz
    refine ⟨?_, z.property.2⟩
    rintro _ ⟨i, hi, rfl⟩
    change e z.val (ratMap D.X (D.datum.root i)) = 0
    rw [← t.inner_rootVector]
    by_cases h : t.rootVector e i = 0
    · rw [h, inner_zero_left]
    · exact hz _ ((t.mem_rootVectors e).mpr ⟨h, i, hi, rfl⟩)
  · rintro hz _ ha
    obtain ⟨_, i, hi, rfl⟩ := (t.mem_rootVectors e).mp ha
    rw [t.inner_rootVector]
    exact hz.1 _ ⟨i, hi, rfl⟩

end Transport

/-- Root data for a proper parabolic face lying inside `q`. -/
structure InnerFace (S T q : Set D.I) where
  levi : Set D.I
  roots : Set D.I
  contains : S ⊆ levi
  proper : levi ⊂ T
  sub : roots ⊆ q

variable [FiniteDimensional ℝ V] (t : Transport R k) (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- Positive relative roots of the intersection with the Levi of `q`. -/
def InnerFace.positive (a : InnerFace S T q) : Finset (t.flat e ∅) :=
  t.rootVectors e ((T ∩ a.roots) \ a.levi)

/-- The relative function of §4.7 for the fixed Euclidean metric. -/
def InnerFace.kernel (a : InnerFace S T q) (H : t.flat e a.levi) : ℂ :=
  splittingFunction (t.rootVectors e T) (t.inside e S) (a.positive t e)
    (t.intoInside e a.contains H)

/-- Enumerate every nonempty positive-root face exactly once. -/
def Enumerates {b : ℕ} (a : Fin b → InnerFace S T q) : Prop :=
  IsRootSet (t.rootVectors e T) ∧ IsLeviSpace (t.rootVectors e T) (t.inside e S) ∧
  Function.Injective (fun j => (a j).positive t e) ∧
  ∀ r, (∃ j, (a j).positive t e = r) ↔ r ∈ faces (t.rootVectors e T) (t.inside e S) ∧ r ≠ ∅

namespace Inherited.Parabolic

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t e} {v₀ : ToralPoint D ℚ} {W : Words I}
  {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q)

private local instance rm : MeasurableSpace (t.relative e S T) := borel _
private local instance rb : BorelSpace (t.relative e S T) := ⟨rfl⟩

/-- The face hull before passing to the stabilizer quotient. -/
def faceWeight (g : rationalPoints Y.C.G) : ℝ :=
  let p := Y.M.project t e Y.height T
  arthurWeight volume (fun b : J.Chambers =>
    Y.parabolics.vertex p g b.val - Y.parabolics.vertex p g 0)

theorem weight_mk (z : RationalLie.Space Y.M.G)
    (hz : J.centralizer z ≤ (rationalPoints.map J.j).range)
    (g : rationalPoints Y.C.G) (l : rationalPoints J.L.G) :
    J.weight z hz g (Quotient.mk _ l) = J.faceWeight (rationalPoints.map J.l l * g) := rfl

theorem faceWeight_mul (m : rationalPoints Y.M.G) (g : rationalPoints Y.C.G) :
    J.faceWeight (rationalPoints.map Y.i m * g) = J.faceWeight g := by
  simp only [faceWeight, LocalParabolics.vertex_mul, add_sub_add_left_eq_sub]

theorem faceWeight_integral (g : rationalPoints Y.C.G) {k : rationalPoints Y.C.G}
    (hk : k ∈ Y.base.model.integralPoints) : J.faceWeight (g * k) = J.faceWeight g := by
  simp only [faceWeight, LocalParabolics.vertex, LocalParabolic.height_mul_of_mem_integralPoints
    _ _ hk]

def Splits {b : ℕ} {a : Fin b → InnerFace S T q}
    (L : ∀ j, Y.Parabolic (a j).levi (a j).roots) : Prop :=
  ∀ g x : rationalPoints Y.C.G,
    (J.faceWeight (g * x) : ℂ) = (J.faceWeight g : ℂ) +
      ∑ j, ((L j).faceWeight g : ℂ) *
        (a j).kernel t e ((L j).heightVector (g * x) - (L j).heightVector g)

end Inherited.Parabolic

/-- Relative splitting for the actual valuation heights with a common
index set and common splitting functions in the two fields. -/
def FaceSplittingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {t : Transport R k}
    {v₀ : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t.Invariant e → t.Position v₀ →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q),
    ∃ (b : ℕ) (a : Fin b → InnerFace S T q),
      Enumerates t e a ∧
      (∃ L : ∀ j, Y.Parabolic (a j).levi (a j).roots, J.Splits (a := a) L) ∧
      (∃ L' : ∀ j, Y'.Parabolic (a j).levi (a j).roots, J'.Splits (a := a) L')

end Langlands.Endoscopy.Weighted.Facet
