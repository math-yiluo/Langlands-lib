import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Langlands.GroupScheme.Lie.SmoothFibreRanks
import Langlands.GroupScheme.IntegralModelReduction
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Lie.GeneralLinearAdjoint
import Langlands.GroupScheme.Reductive.RootDatum

/-! # Lie dimension of smooth integral models

For a smooth integral model of an affine group over the fraction field of a domain, the Lie
dimension of its base change to a field does not depend on the field; in particular, over a local
domain, the special fibre has the Lie dimension of the generic group. The Lie dimension of `GL_N`
over a field is `N ^ 2`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

/-- The base change of an integral model to a field is affine over that field. -/
local instance baseChange_isAffineHom (M : IntegralModel R K G) (L : Type u) [Field L]
    [Algebra R L] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap R L)).obj M.group).X.hom :=
  inferInstanceAs (IsAffineHom
    (CategoryTheory.Limits.pullback.snd M.group.X.hom (algebraBaseMap R L)))

omit [IsAffineHom G.X.hom] in
/-- For a smooth integral model, the base changes to any two fields over the base ring have the
same Lie dimension: both equal the rank of the Lie algebra at a point of the connected base. -/
theorem lieDimension_baseChange_eq (M : IntegralModel R K G) (hM : M.IsSmooth)
    (L L' : Type u) [Field L] [Algebra R L] [Field L'] [Algebra R L'] :
    Lie.dimension ((GroupScheme.baseChange (algebraBaseMap R L)).obj M.group) =
      Lie.dimension ((GroupScheme.baseChange (algebraBaseMap R L')).obj M.group) := by
  let : Smooth M.group.X.hom := hM
  rw [Lie.dimension_baseChange_eq_rankAtStalk (R := CommRingCat.of R) M.group L,
    Lie.dimension_baseChange_eq_rankAtStalk (R := CommRingCat.of R) M.group L']
  exact (Lie.isLocallyConstant_lieRank (R := CommRingCat.of R) M.group).apply_eq_of_preconnectedSpace _ _

/-- The special fibre of a smooth integral model over a local domain has the Lie dimension of the
generic group. -/
theorem lieDimension_specialFibre_eq [IsLocalRing R] (M : IntegralModel R K G)
    (hM : M.IsSmooth) :
    Lie.dimension M.specialFibre = Lie.dimension G := by
  have h1 : Lie.dimension M.specialFibre = Lie.dimension
      ((GroupScheme.baseChange (algebraBaseMap R (IsLocalRing.ResidueField R))).obj M.group) :=
    rfl
  have h2 : Lie.dimension G = Lie.dimension
      ((GroupScheme.baseChange (algebraBaseMap R K)).obj M.group) :=
    (Lie.targetEquiv M.genericIso K).finrank_eq.symm
  rw [h1, h2]
  exact lieDimension_baseChange_eq M hM _ _

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme.GeneralLinear

/-- The Lie dimension of `GL_N` over a field `k` is `N ^ 2`: its Lie algebra is the space of
`N × N` matrices over `k`. -/
theorem lieDimension_groupScheme (N : ℕ) (k : Type u) [Field k] :
    Lie.dimension (groupScheme (Fin N) (CommRingCat.of k)) = N ^ 2 := by
  have e := DualNumber.pointKernelLinearEquiv (n := Fin N) (R := CommRingCat.of k) (A := k)
  unfold Lie.dimension
  rw [← e.finrank_eq, Module.finrank_matrix]
  simp [sq]

end Langlands.GroupScheme.GeneralLinear
