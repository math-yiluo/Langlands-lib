import Langlands.Endoscopy.Weighted.StableMeasure
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.FixedHaar
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Lie.SmoothFiniteProjective
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability

/-! # Actual rational Lie algebras and the unit of an integral model -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory TopologicalSpace MulAction
open GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie

universe u i j k

variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- Lie algebra at the base field, with the bracket on the tangent kernel. -/
abbrev Space := Additive (lieKernel G F)

/-- Adjoint action via the coefficient point of each rational section. -/
scoped instance rationalAdjoint : MulAction (rationalPoints G) (Space G) where
  smul g x := GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g) x
  one_smul x := by
    change GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G 1) x = x
    simp only [map_one, Module.End.one_apply]
  mul_smul g h x := by
    change GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G (g * h)) x = _
    rw [map_mul, map_mul, Module.End.mul_apply]
    rfl

/-- Conjugation by a rational point acts by a Lie algebra automorphism. -/
def conjugation [LocallyOfFiniteType G.X.hom] (g : rationalPoints G) :
    Space G ≃ₗ⁅F⁆ Space G where
  toFun x := g • x
  invFun x := g⁻¹ • x
  left_inv := inv_smul_smul g
  right_inv := smul_inv_smul g
  map_add' := map_add (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g))
  map_smul' := map_smul (GroupScheme.adjoint G F (AffineWeil.sectionsCoeffEquiv F G g))
  map_lie' {x y} := Lie.adjoint_lie F (AffineWeil.sectionsCoeffEquiv F G g) x y

variable {G} [ValuativeRel F] (M : IntegralModel ↥𝒪[F] F G)

/-- The image of the integral Lie module in the tangent kernel. -/
def lattice : Set (Space G) :=
  {x | (GenericLie.equiv ↥𝒪[F] G).symm x ∈ M.lieLattice}

/-- Invariance under the integral subgroup of the model. -/
theorem smul_mem_lattice {g : rationalPoints G} (hg : g ∈ M.integralPoints) (x : Space G) :
    g • x ∈ lattice M ↔ x ∈ lattice M := by
  have forward {r : rationalPoints G} (hr : r ∈ M.integralPoints) (y : Space G)
      (hy : y ∈ lattice M) : r • y ∈ lattice M := by
    have hy' : (GenericLie.equiv ↥𝒪[F] G).symm y ∈ M.lieLattice := hy
    have h := M.adjoint_mem_lieLattice hr hy'
    rw [GenericLie.adjoint_apply, LinearEquiv.apply_symm_apply] at h
    exact h
  refine ⟨fun h => ?_, forward hg x⟩
  simpa only [inv_smul_smul] using forward (M.integralPoints.inv_mem hg) _ h

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

local instance pointTop {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

/-- On rational points a closed representative of the Lie-element centralizer
identifies topologically with the stabilizer used in the quotient integral. -/
def StabilizerStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] : Prop :=
  ∀ x : Space G, IsClosed (stabilizer (rationalPoints G) x : Set (rationalPoints G)) ∧
    ∀ {J : GroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left] (j : J ⟶ G), IsClosedSubgroup j →
      (Lie.elementCentralizer G x.toMul).IsRepresentedBy j →
      ∃ e : rationalPoints J ≃ₜ* stabilizer (rationalPoints G) x,
        ∀ z, (e z).val = rationalPoints.map j z

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local instance : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
local instance : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
local instance : MeasurableSpace (rationalPoints G) := borel _
local instance : BorelSpace (rationalPoints G) := ⟨rfl⟩

/-- The compact open normalization set. -/
def compactUnit : PositiveCompacts (rationalPoints G) where
  carrier := M.integralPoints
  isCompact' := M.isCompact_integralPoints_localField
  interior_nonempty' := by
    rw [M.isOpen_integralPoints_localField.interior_eq]
    exact ⟨1, M.integralPoints.one_mem⟩

/-- Haar measure normalized on the integral subgroup. -/
def groupHaar : Measure (rationalPoints G) := Measure.haarMeasure (compactUnit M)

instance : (groupHaar M).IsHaarMeasure := by unfold groupHaar; infer_instance

omit [IsAffineHom G.X.hom] in
theorem groupHaar_self : groupHaar M (M.integralPoints : Set (rationalPoints G)) = 1 :=
  Measure.haarMeasure_self (K₀ := compactUnit M)

/-- Put a family of rational Lie elements and projected vertices into the
weighted class sum, with the canonical adjoint action and the model unit. -/
def ofModel [Smooth G.X.hom] {C : Type k} [Finite C] (point : C → Space G)
    (closed : ∀ c, IsClosed (stabilizer (rationalPoints G) (point c) : Set (rationalPoints G)))
    {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (dv : Measure V)
    [dv.IsAddHaarMeasure] (Y : ∀ c, LeftQuotient (stabilizer (rationalPoints G) (point c)) → I → V) :
    LieSumData.{u,u,u,i,j,k} F where
  L := Space G
  dim := Lie.finite_lieKernel_of_smooth G
  G := rationalPoints G
  dg := groupHaar M
  C := C
  point := point
  closed := closed
  quot := fun _ => borel _
  borelQ := fun c => by
    let : MeasurableSpace (LeftQuotient (stabilizer (rationalPoints G) (point c))) := borel _
    exact ⟨rfl⟩
  U := lattice M
  I := I
  V := V
  «μ» := dv
  Y := Y

end Langlands.Endoscopy.Weighted.RationalLie
