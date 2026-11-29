import Langlands.GroupScheme.CentralSimpleNormOneSplitting
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.Algebra.CentralSimple.FiniteGaloisSplitting

/-! # The unit group scheme over a matrix splitting field -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteAlgebraUnits

universe u

open Langlands.CentralSimple Langlands.ReducedNorm
open CentralSimpleUnits.Splitting (baseMap coefficients splittingMap_naturality)

attribute [local instance] CentralSimpleUnits.Splitting.sectionsAlgebra
  CentralSimpleUnits.Splitting.sectionsScalarTower

variable (K A : Type u) [Field K] [Ring A] [Algebra K A]
  {d : ℕ} (b : Module.Basis (Fin d) K A)
  {L : Type u} [Field L] [Algebra K L]
  (e : L ⊗[K] A ≃ₐ[L] Matrix (Fin (reducedDegree K A)) (Fin (reducedDegree K A)) L)

local notation "G" => groupScheme b
local notation "Gₗ" => Functor.obj (GroupScheme.baseChange (baseMap (K := K) (L := L))) G
local notation "m" => Fin (reducedDegree K A)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The base change of the unit group has the section matrices supplied by the splitting chart. -/
def splittingPointsEquiv (T : Over (Spec (CommRingCat.of L))) :
    (T ⟶ (Gₗ).X) ≃* Matrix.GeneralLinearGroup m Γ(T.left, ⊤) :=
  (baseChangePointsEquiv (baseMap (K := K) (L := L)) G T).trans
    ((pointsEquiv b ((Over.map (baseMap (K := K) (L := L))).obj T)).trans
      (Units.mapEquiv (extendSplittingChart e (coefficients (K := K) T)).toMulEquiv))

private theorem splittingPointsEquiv_val (T : Over (Spec (CommRingCat.of L)))
    (x : T ⟶ (Gₗ).X) :
    (splittingPointsEquiv K A b e T x : Matrix m m Γ(T.left, ⊤)) =
      splittingMap e (coefficients (K := K) T)
        ((pointsEquiv b ((Over.map (baseMap (K := K) (L := L))).obj T)
          (baseChangePointsEquiv (baseMap (K := K) (L := L)) G T x)).val :
            coefficients (K := K) T ⊗[K] A) := rfl

theorem splittingPointsEquiv_naturality
    {T T' : Over (Spec (CommRingCat.of L))} (a : T' ⟶ T) (x : T ⟶ (Gₗ).X) :
    splittingPointsEquiv K A b e T' (a ≫ x) =
      Matrix.GeneralLinearGroup.map a.left.appTop.hom (splittingPointsEquiv K A b e T x) := by
  apply Units.ext
  rw [splittingPointsEquiv_val, baseChangePointsEquiv_naturality, pointsEquiv_naturality]
  change splittingMap e (coefficients (K := K) T')
    (Algebra.TensorProduct.map
      ((algΓ (CommRingCat.of K)).map ((Over.map (baseMap (K := K) (L := L))).map a)).unop.hom
      (AlgHom.id K A) _) = _
  rw [splittingMap_naturality K A e _ (fun l =>
    ((algΓ (CommRingCat.of L)).map a).unop.hom.commutes l)]
  rfl

/-- A matrix splitting chart identifies the actual unit group scheme with
the full general-linear group after base change to the splitting field. -/
def splittingIso :
    Gₗ ≅ GeneralLinear.groupScheme m (CommRingCat.of L) :=
  isoOfPointModels (fun T => Matrix.GeneralLinearGroup m Γ(T.left, ⊤))
    (fun a => Matrix.GeneralLinearGroup.map a.left.appTop.hom)
    (splittingPointsEquiv K A b e)
    (GeneralLinear.pointsEquiv m (CommRingCat.of L))
    (splittingPointsEquiv_naturality K A b e)
    (fun {_ _} a y => GeneralLinear.pointsEquiv_naturality a y)

/-- The unit group scheme of a finite-dimensional central simple algebra is connected reductive. -/
theorem isConnectedReductive [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] :
    IsConnectedReductive G := by
  let L := finiteGaloisSplittingField K A
  let e := finiteGaloisSplittingChart K A
  apply IsConnectedReductive.of_fieldExtension (K := L)
  exact IsConnectedReductive.of_iso (splittingIso K A b e)
    (isConnectedReductive_generalLinear L m)

end Langlands.GroupScheme.FiniteAlgebraUnits
