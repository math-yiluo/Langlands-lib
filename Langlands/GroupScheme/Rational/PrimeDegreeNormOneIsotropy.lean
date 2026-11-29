import Langlands.Algebra.CentralSimple.ReducedNormCoefficientTower
import Langlands.GroupScheme.CentralSimpleNormOneSplitting
import Langlands.GroupScheme.SimplyConnected.AnisotropicInnerTypeADivisionModel
import Langlands.GroupScheme.Rational.CentralSimpleMaximalSubfieldTorus
import Langlands.ClassFieldTheory.Local.DivisionEmbeddingFromSplitting

/-! # Prime-degree norm-one groups and maximal tori after isotropy -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.CentralSimple Langlands.Brauer
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.CentralSimpleUnits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

section BaseChange

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (A : CSA.{u, u} K)

local notation "b[" K "," L "]" => algebraBaseMap K L

local instance towerSectionAlgebra (U : Over (Spec (CommRingCat.of L))) :
    Algebra L (Splitting.coefficients (K := K) U) :=
  inferInstanceAs (Algebra L ((algΓ (CommRingCat.of L)).obj U).unop)

local instance towerSectionScalarTower (U : Over (Spec (CommRingCat.of L))) :
    IsScalarTower K L (Splitting.coefficients (K := K) U) := by
  apply IsScalarTower.of_algebraMap_eq'
  apply RingHom.ext
  intro r
  change (U.hom ≫ b[K,L]).appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv r) =
    U.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of L)).inv (algebraMap K L r))
  rw [Scheme.Hom.comp_appTop]
  exact congrArg U.hom.appTop
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (algebraMap K L))) r).symm

private def normOneTowerUnitsEquiv (U : Over (Spec (CommRingCat.of L))) :
    reducedNormOne L (Brauer.baseChange L A) ((algΓ (CommRingCat.of L)).obj U).unop ≃*
      reducedNormOne K A (Splitting.coefficients (K := K) U) := by
  let R := Splitting.coefficients (K := K) U
  apply WeilGm.kernelModelEquiv (reducedNormUnits L (Brauer.baseChange L A) R)
    (reducedNormUnits K A R) (Units.mapEquiv (coefficientTowerEquiv A L R).toMulEquiv)
    (MulEquiv.refl _)
  intro x
  apply Units.ext
  exact reducedNorm_coefficientTowerEquiv A L R x.val

private def baseChangedNormOnePointsEquiv (U : Over (Spec (CommRingCat.of L))) :
    (U ⟶ (normOne L (Brauer.baseChange L A)).X) ≃*
      (U ⟶ ((GroupScheme.baseChange b[K,L]).obj (normOne K A)).X) :=
  (normOnePointsEquiv L (Brauer.baseChange L A) U).trans ((normOneTowerUnitsEquiv K L A U).trans
    ((normOnePointsEquiv K A ((Over.map b[K,L]).obj U)).symm.trans
      (baseChangePointsEquiv b[K,L] (normOne K A) U).symm))

private theorem baseChangedNormOnePointsEquiv_natural
    {U V : Over (Spec (CommRingCat.of L))} (f : V ⟶ U) (x : U ⟶ (normOne L (Brauer.baseChange L A)).X) :
    baseChangedNormOnePointsEquiv K L A V (f ≫ x) =
      f ≫ baseChangedNormOnePointsEquiv K L A U x := by
  let fK := (Over.map b[K,L]).map f
  apply (baseChangePointsEquiv b[K,L] (normOne K A) V).injective
  apply (normOnePointsEquiv K A ((Over.map b[K,L]).obj V)).injective
  rw [baseChangePointsEquiv_naturality, normOnePointsEquiv_naturality]
  simp only [baseChangedNormOnePointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [normOnePointsEquiv_naturality]
  apply Subtype.ext
  apply Units.ext
  exact coefficientTowerEquiv_naturality A L
    (R := Splitting.coefficients (K := K) U) (S := Splitting.coefficients (K := K) V)
    (((algΓ (CommRingCat.of L)).map f).unop.hom)
    (normOnePointsEquiv L (Brauer.baseChange L A) U x).val.val

/-- Base change of the actual reduced-norm-one group is the reduced-norm-one group
of the scalar-extended central simple algebra. -/
def normOneBaseChangeIso :
    (GroupScheme.baseChange b[K,L]).obj (normOne K A) ≅ normOne L (Brauer.baseChange L A) :=
  (isoOfPoints (baseChangedNormOnePointsEquiv K L A)
    (baseChangedNormOnePointsEquiv_natural K L A)).symm

end BaseChange

/-- In prime reduced degree, isotropy of a norm-one group forces the algebra to split. -/
theorem isSplit_of_prime_of_normOne_isotropic (F : Type u) [Field F] (A : CSA.{u, u} F)
    (hp : (reducedDegree F A).Prime) (hiso : ¬ IsAnisotropic (normOne F A)) : IsSplit A := by
  obtain ⟨m, hm, D, hD, hFD, hdf, hdc, chart, ⟨z⟩⟩ := exists_matrix_division_model F A
  have hm₁ : m ≠ 1 := by
    intro he
    apply hiso
    change splitRank (normOne F A) = 0
    rw [splitRank_eq_of_iso z, matrixNormOneSplitRank F D m, he]
    rfl
  have hdim : Module.finrank F A = m * m * Module.finrank F D := by
    rw [chart.toLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  rw [finrank_eq_reducedDegree_mul_self F A, finrank_eq_reducedDegree_mul_self F D] at hdim
  have hdeg : reducedDegree F A = m * reducedDegree F D := Nat.mul_self_inj.mp
    (hdim.trans (by ring))
  have hm' : m = reducedDegree F A :=
    (hp.eq_one_or_self_of_dvd m ⟨reducedDegree F D, hdeg⟩).resolve_left hm₁
  have hDdeg : reducedDegree F D = 1 := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm.ne)
    rw [← hdeg, mul_one, hm']
  have hDdim : Module.finrank F D = 1 := by
    rw [finrank_eq_reducedDegree_mul_self F D, hDdeg, mul_one]
  obtain ⟨e⟩ := Module.nonempty_algEquiv_iff_finrank_eq_one.mpr hDdim
  exact ⟨m, Nat.pos_of_ne_zero hm.ne, ⟨chart.trans e.symm.mapMatrix⟩⟩

end Langlands.GroupScheme.CentralSimpleUnits

namespace Langlands.GroupScheme

open CentralSimpleUnits

/-- An anisotropic simply connected inner type A group of prime reduced degree has a
maximal norm-one torus split by a Galois extension of that degree whenever it becomes
isotropic over the extension. -/
theorem exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime
    (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (n : ℕ) (hp : (n + 1).Prime)
    (hL : Module.finrank F L = n + 1)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (hsc : IsSimplyConnected G)
    (han : IsAnisotropic G) (hA : d.HasInnerTypeA n)
    (hiso : ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F L)).obj G)) :
    ∃ i : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ G,
      IsMaximalTorus i ∧ IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj
        (WeilGm.normOne (CommRingCat.of F) L)) := by
  obtain ⟨D, hD, hFD, hdf, hdc, hdeg, ⟨z⟩⟩ :=
    centralDivisionNormOnePresentation_of_anisotropic_innerTypeA d n hsc han hA
  let A := Langlands.CentralDivision.divisionAlgebraCSA F D
  let BC := GroupScheme.baseChange (algebraBaseMap F L)
  have hred : reducedDegree L (Brauer.baseChange L A) = n + 1 :=
    (reducedDegree_baseChange F A L).trans hdeg
  let zL : BC.obj G ≅ normOne L (Brauer.baseChange L A) :=
    BC.mapIso z ≪≫ normOneBaseChangeIso F L A
  have hsplit : IsSplit (Brauer.baseChange L A) := by
    apply isSplit_of_prime_of_normOne_isotropic L _ (hred.symm ▸ hp)
    intro h
    exact hiso ((splitRank_eq_of_iso zL).trans h)
  let emb := Langlands.CentralDivision.embeddingOfSplitOfReducedDegree F D L
    (hL.trans hdeg.symm) hsplit
  obtain ⟨m, _, ⟨c⟩⟩ := hsplit
  let chart := canonicalSizeChart F D c
  obtain ⟨hmax, hsplitT⟩ := centralSimpleMaximalSubfieldTorus F L D emb
    (hL.trans hdeg.symm) ⟨chart⟩
  exact ⟨subfieldNormOneHom emb (hL.trans hdeg.symm) ≫ z.inv,
    hmax.comp_iso z.symm, hsplitT⟩

/-- Prime-degree inner type A groups that become isotropic over a Galois extension of
that degree contain its norm-one torus as a maximal torus, provided the group is
anisotropic and simply connected. -/
def PrimeDegreeNormOneIsotropyStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [IsGalois F L] (n : ℕ), (n + 1).Prime →
    Module.finrank F L = n + 1 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G),
      IsSimplyConnected G → IsAnisotropic G → d.HasInnerTypeA n →
      (¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F L)).obj G)) →
      ∃ i : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ G,
        IsMaximalTorus i ∧ IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj
          (WeilGm.normOne (CommRingCat.of F) L))

theorem primeDegreeNormOneIsotropy : PrimeDegreeNormOneIsotropyStatement.{u} := by
  intro F L _ _ _ _ _ _ n hp hL G _ _ d hsc han hA hiso
  exact exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime F L n hp hL d hsc han hA hiso

end Langlands.GroupScheme
