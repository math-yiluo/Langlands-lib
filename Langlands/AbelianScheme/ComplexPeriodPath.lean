import Langlands.AbelianScheme.ComplexPeriodFamiliesStatement
import Langlands.AbelianScheme.Tate.FiniteTransport
import Langlands.AbelianScheme.Tate.GeometricTorsionReduction
import Langlands.AlgebraicGeometry.PointManifold.Analytic.ComplexFiniteEtalePath

/-! # Étale transport of the torsion of a complex period basis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj unitInterval

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme

variable {S : Over ComplexBase} (A : AbelianScheme S.left)
  {system : ComplexExponentialSystem} {p : RationalPoint ℂ S}
  (N : ComplexPeriodNeighborhood A system p)

local instance (X : Over ComplexBase) : TopologicalSpace (RationalPoint ℂ X) :=
  rationalSchemeTopology ℂ X

/-- The diagonal period torsion, transported from the actual abelian fiber
to the geometric test scheme for the original family. -/
def complexFamilyPeriodLevel (q : N.neighborhood) (n : ℕ) (hn : 0 < n) (i : Fin N.rank) :
    Tate.Level A (Over.mk q.val.left) n :=
  (GroupScheme.Tate.fibreTorsionLinearEquiv A.toGrp q.val.left n)
    ((system.obj (complexAbelianFiber A q.val)).periodTorsionMap n hn (N.periodBasis q i))

variable (htor : TorsionFiniteEtaleStatement.{0})
  (n : ℕ) (hn : 0 < n) (hu : IsUnit (n : Γ(S.left, ⊤)))

local notation "Y" => Tate.torsionCover htor A n hn hu
local notation "T" => overComplex S Y

private def torsionTotalInclusion : T ⟶ complexAbelianTotal A :=
  Over.homMk (kernelι (multiplication A.toGrp n)).hom.hom.left (by
    change (kernelι (multiplication A.toGrp n)).hom.hom.left ≫ A.X.hom ≫ S.hom =
      (GroupScheme.kernel (multiplication A.toGrp n)).X.hom ≫ S.hom
    rw [← Category.assoc, Over.w (kernelι (multiplication A.toGrp n)).hom.hom])

private def periodKernelPoint (q : N.neighborhood) (i : Fin N.rank) : Fiber q.val.left Y :=
  ((Tate.kernelLevelEquiv A (Over.mk q.val.left) n).symm
    (complexFamilyPeriodLevel A N q n hn i)).toMul

private def torsionPeriodPoint (q : N.neighborhood) (i : Fin N.rank) : RationalPoint ℂ T :=
  (complexPointFiberEquiv q.val Y (periodKernelPoint A N htor n hn hu q i)).val

private theorem torsionPeriodPoint_inclusion (q : N.neighborhood) (i : Fin N.rank) :
    torsionPeriodPoint A N htor n hn hu q i ≫ torsionTotalInclusion A htor n hn hu =
      complexAbelianFiberPoint A q.val
        (GroupScheme.Tate.toSection (complexAbelianFiber A q.val).toGrp complexTest n
          ((system.obj (complexAbelianFiber A q.val)).periodTorsionMap n hn (N.periodBasis q i))) := by
  let x := (system.obj (complexAbelianFiber A q.val)).periodTorsionMap n hn (N.periodBasis q i)
  let y := (GroupScheme.Tate.fibreTorsionLinearEquiv A.toGrp q.val.left n) x
  let z := (Tate.kernelLevelEquiv A (Over.mk q.val.left) n).symm y
  have hy : (Tate.kernelLevelEquiv A (Over.mk q.val.left) n) z = y := AddEquiv.apply_symm_apply _ _
  have he := congrArg (fun w : Tate.Level A (Over.mk q.val.left) n =>
    (Additive.toMul (GroupScheme.Tate.toSection A.toGrp (Over.mk q.val.left) n w)).left) hy
  apply Over.OverMorphism.ext
  change (z.toMul ≫ (kernelι (multiplication A.toGrp n)).hom.hom).left =
    (Additive.toMul (GroupScheme.Tate.toSection _ complexTest n x)).left ≫
      pullback.fst A.X.hom q.val.left
  change (z.toMul ≫ (kernelι (multiplication A.toGrp n)).hom.hom).left = _ at he
  rw [he]
  change (Additive.toMul (GroupScheme.Tate.toSection A.toGrp (Over.mk q.val.left) n
    (GroupScheme.Tate.levelRestrict A.toGrp _ n
      (GroupScheme.Tate.levelBaseChange q.val.left A.toGrp complexTest n x)))).left = _
  rw [GroupScheme.Tate.toSection_levelRestrict, GroupScheme.Tate.toSection_levelBaseChange,
    Over.comp_left, GroupScheme.baseChangePointsEquiv_left]
  exact Category.id_comp _

private theorem continuous_torsionPeriodPoint (i : Fin N.rank) :
    Continuous (fun q => torsionPeriodPoint A N htor n hn hu q i) := by
  let f := torsionTotalInclusion A htor n hn hu
  let : IsClosedImmersion f.left := kernelι_isClosedImmersion (multiplication A.toGrp n)
  apply (isEmbedding_rationalSchemePointMap ℂ f).continuous_iff.mpr
  have he : (fun r : RationalPoint ℂ T => r ≫ f) ∘
      (fun q => torsionPeriodPoint A N htor n hn hu q i) = _ :=
    funext fun q => torsionPeriodPoint_inclusion A N htor n hn hu q i
  rw [he]
  exact N.continuous_torsion n hn i

variable {d : ℕ} [IsAffine S.left] (hS : SmoothOfRelativeDimension d S.hom)
  {q r : N.neighborhood} (γ : Path q r)

/-- The analytic path in a period neighborhood, followed in the original
complex point space, gives an actual étale path between the two fibers. -/
def complexPeriodNeighborhoodPath
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z)) :
    fiberFunctor q.val.left hq ≅ fiberFunctor r.val.left hr :=
  complexFiberFunctorPath hS (γ.map continuous_subtype_val) hq hr

/-- Étale transport along the analytic path carries the actual division
points of each period basis vector to the corresponding division points. -/
theorem levelTransport_complexFamilyPeriodLevel
    (hq : ∀ Z : Cover S.left, Finite (Fiber q.val.left Z))
    (hr : ∀ Z : Cover S.left, Finite (Fiber r.val.left Z)) (i : Fin N.rank) :
    Tate.levelTransport htor A n hn hu (complexPeriodNeighborhoodPath A N hS γ hq hr)
      (complexFamilyPeriodLevel A N q n hn i) = complexFamilyPeriodLevel A N r n hn i := by
  let α := complexPeriodNeighborhoodPath A N hS γ hq hr
  let x := periodKernelPoint A N htor n hn hu q i
  let y := periodKernelPoint A N htor n hn hu r i
  let F : C(unitInterval, RationalPoint ℂ T) :=
    (⟨fun z => torsionPeriodPoint A N htor n hn hu z i,
      continuous_torsionPeriodPoint A N htor n hn hu i⟩ : C(_, _)).comp γ.toContinuousMap
  have hF : (fun z : RationalPoint ℂ T => z ≫ overComplexProjection S Y) ∘ F =
      γ.map continuous_subtype_val := by
    funext t
    exact (complexPointFiberEquiv (γ t).val Y
      (periodKernelPoint A N htor n hn hu (γ t) i)).property
  have h₀ : F 0 = (complexPointFiberEquiv q.val Y x).val := by
    change torsionPeriodPoint A N htor n hn hu (γ 0) i = _
    rw [γ.source]
    rfl
  have h₁ : F 1 = (complexPointFiberEquiv r.val Y y).val := by
    change torsionPeriodPoint A N htor n hn hu (γ 1) i = _
    rw [γ.target]
    rfl
  have he : α.hom.app Y x = y := (complexPointFiberEquiv r.val Y).injective
    (Subtype.ext ((complexFiberFunctorPath_eq_of_lift hS (γ.map continuous_subtype_val)
      hq hr Y x F hF h₀).trans h₁))
  change Tate.levelTransport htor A n hn hu α _ = _
  rw [← (Tate.kernelLevelEquiv A (Over.mk q.val.left) n).apply_symm_apply
    (complexFamilyPeriodLevel A N q n hn i), Tate.levelTransport_kernel]
  change (Tate.kernelLevelEquiv A (Over.mk r.val.left) n) (Additive.ofMul (α.hom.app Y x)) = _
  rw [he]
  exact AddEquiv.apply_symm_apply _ _

end Langlands.AbelianScheme
