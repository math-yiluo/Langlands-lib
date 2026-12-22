import Langlands.Endoscopy.Weighted.ScalarChartPairing
import Langlands.Endoscopy.Weighted.ScalarCharacterPeriod
import Langlands.Endoscopy.Weighted.ScalarRepresentatives
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # Scalar extension of the weights in ordinary torus charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.StarActionFiniteStage GroupScheme.TorusPointsTensorGalois
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie ScalarTorusCup
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

open LocalLieFamily LocalDuality Multiplicative

namespace ScalarTorusCup

/-- Enlarge a finite Galois splitting field inside the upper separable closure
so that it contains the image of the upper local field. -/
theorem common_field {F E R : Type u} [Field F] [Field E] [Field R]
    [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [Algebra F R] [Algebra E R] [IsScalarTower F E R] [IsSepClosed R]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (ht : IsTorus T.toGrp) :
    ∃ (P : IntermediateField F R) (_ : Algebra E P),
      IsScalarTower F E P ∧ IsScalarTower E P R ∧ FiniteDimensional F P ∧ IsGalois F P ∧
        IsSplitTorus (baseChanged F P T).toGrp := by
  obtain ⟨Q, hq, hq', hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside R T.toGrp ht
  let i := IsScalarTower.toAlgHom F E R
  let D := i.fieldRange
  have : FiniteDimensional F D := Module.Finite.equiv i.equivFieldRange.toLinearEquiv
  have : IsGalois F D := IsGalois.of_algEquiv i.equivFieldRange
  let P : IntermediateField F R := D ⊔ Q
  let t : E →ₐ[F] P := (IntermediateField.inclusion (show D ≤ P from le_sup_left)).comp
    i.equivFieldRange.toAlgHom
  let : Algebra E P := t.toRingHom.toAlgebra
  have : IsScalarTower F E P := IsScalarTower.of_algHom t
  have : IsScalarTower E P R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    WeilProductRestriction.isSplitTorus_of_le (show Q ≤ P from le_sup_right) hs⟩

end ScalarTorusCup

variable {F E : Type u} [Field F] [Field E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient E Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    {U : LocalLieFamily C e} {U' : LocalLieFamily C' e}
    {b : RegularParameter π ρ S} {b' : RegularParameter π' ρ S}
    {X : ToralPoint D (SeparableClosure F)} {Y : ToralPoint D (SeparableClosure E)}

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure E

variable [Algebra F E] [Algebra F (SeparableClosure E)] [IsScalarTower F E (SeparableClosure E)]
    {H : LeviExtension C.i C'.i} (A : TorusAlignment C C' H)
    (j : SeparableClosure F ≃ₐ[F] SeparableClosure E)

variable (B : OrdinaryChart U b X) (B' : OrdinaryChart U' b' Y)

/-- The value of the inverse fixed dual parameter on a cocharacter defined
over an intermediate field of the ordinary chart. -/
def LocalLieFamily.OrdinaryChart.fieldEvaluation (P : Type u) [Field P] [Algebra F P]
    [Algebra P Ω] [IsScalarTower F P Ω] (κ : fixedDual (torusAction F Ω B.T)) :
    cocharacterLattice (baseChanged F P B.T) → ℂˣ :=
  fun ν => (κ⁻¹).val (ofAdd (cocharacterLattice.towerExtension F P Ω B.T ν))

theorem LocalLieFamily.OrdinaryChart.fieldEvaluation_eq {P : Type u} [Field P] [Algebra F P]
    [Algebra P Ω] [IsScalarTower F P Ω] {κ : fixedDual (torusAction F Ω B.T)}
    {χ : D.Y → ℂ} (h : ∀ y, ((κ⁻¹).val (ofAdd (B.cocharacters y)) : ℂ) = χ y)
    (ν : cocharacterLattice (baseChanged F P B.T)) :
    (B.fieldEvaluation P κ ν : ℂ) = χ (B.fieldCoordinates P ν) := by
  have he := h (B.cocharacters.symm (cocharacterLattice.towerExtension F P Ω B.T ν))
  rw [LinearEquiv.apply_symm_apply] at he
  exact he

variable {P : Type u} [Field P] [Algebra F P] [Algebra E P] [IsScalarTower F E P]
    [Algebra P (SeparableClosure F)] [IsScalarTower F P (SeparableClosure F)]
    [Algebra P (SeparableClosure E)] [IsScalarTower E P (SeparableClosure E)]
    (a : baseChanged F E B.T ≅ B'.T) (n : rationalPoints C'.M)
    (ha : groupMap a ≫ B'.j = (GroupScheme.baseChange (algebraBaseMap F E)).map B.j ≫
      (conjugated H.levi n).hom)
    (hy : n • scalarLie H.levi (U.y b) = U'.y b')
    (hj : A.sep = Spec.map (CommRingCat.ofHom j.toRingEquiv.toRingHom))
    (hY : ∀ x, j (X x) = Y x)

variable {χ : D.Y → ℂ} {w : (U.family.data b).C → ℂ} {w' : (U'.family.data b').C → ℂ}
    [FiniteDimensional F E] [IsGalois F E] [ValuativeExtension F E]
    [FiniteDimensional F P] [IsGalois F P] [IsScalarTower F P (SeparableClosure E)]

include ha hy hj hY in
/-- Over a common finite splitting field the two ordinary evaluations are
related by the degree power, whenever the class representatives match. -/
theorem TorusAlignment.scalar_evaluation_over (hjP : ∀ z : P, j (algebraMap P Ω z) = algebraMap P L z)
    (hs : IsSplitTorus (baseChanged F P B.T).toGrp) (hc : Continuous (algebraMap F E))
    (hw : B.Evaluates w χ) (hw' : B'.Evaluates w' χ)
    (c : LeviClasses (U.y b)) (d : LeviClasses (U'.y b')) (m : rationalPoints C'.M)
    (hm : endpoint L C'.M (U'.y b') ((U'.orbit b').A.repr d) =
      m • scalarLie H.levi (endpoint Ω C.M (U.y b) ((U.orbit b).A.repr c))) :
    w' d = w c ^ Module.finrank F E := by
  have : IsSepClosure F L := ⟨inferInstance, Algebra.IsSeparable.trans F E L⟩
  have : IsGalois E P := IsGalois.tower_top_of_isGalois F E P
  have : FiniteDimensional E P := Module.Finite.of_restrictScalars_finite F E P
  have hs' : IsSplitTorus (baseChanged E P B'.T).toGrp :=
    IsSplitTorus.of_iso (CommGroupScheme.groupIso (factor a P).symm) hs
  obtain ⟨κ, rfl, hk⟩ := hw
  obtain ⟨κ', rfl, hk'⟩ := hw'
  have he (ν : cocharacterLattice (baseChanged F P B.T)) :
      B.fieldEvaluation P κ ν = B'.fieldEvaluation P κ' (cocharacterLattice.congr (factor a P) ν) := by
    apply Units.ext
    rw [B.fieldEvaluation_eq hk, B'.fieldEvaluation_eq hk', A.chart_coordinates j B B' a n ha hy hj hY hjP]
  have hbase : scalarLie (conjugated H.levi n) (U.y b) = U'.y b' :=
    (scalarLie_conjugated H.levi n _).trans hy
  have hclass := scalar_classInvariant j (conjugated H.levi n) B.j B.hj B'.j B'.hj a ha hjP hs
    (U.orbit b).A (U'.orbit b').A c d hbase (m * n⁻¹) (hm.trans (scalarLie_relative H.levi m n _).symm)
  have hval := (ofIso a j hjP hs).value hc B.hm.1 B'.hm.1 hs hs' κ⁻¹ κ'⁻¹ he hclass B.hd B'.hd
  rw [OrdinaryChart.character, OrdinaryChart.character, classWeight_eq, classWeight_eq,
    ← Units.val_pow_eq_pow_val]
  exact congrArg Units.val hval

include hy hj hY in
/-- The scalar degree power formula, using only rational matching at the
base vector and at the class in question. -/
theorem TorusAlignment.scalar_evaluation_pow (hc : Continuous (algebraMap F E))
    (hw : B.Evaluates w χ) (hw' : B'.Evaluates w' χ)
    (c : LeviClasses (U.y b)) (d : LeviClasses (U'.y b')) (m : rationalPoints C'.M)
    (hm : U'.leviPoint b' d = m • H.leviLie (U.leviPoint b c)) :
    w' d = w c ^ Module.finrank F E := by
  obtain ⟨R, hR, hF, hE, hfin, hgal, hs⟩ :=
    common_field (E := E) (R := L) B.T B.hm.1
  let t : R →ₐ[F] Ω := j.symm.toAlgHom.comp R.val
  let : Algebra R Ω := t.toRingHom.toAlgebra
  have : IsScalarTower F R Ω := IsScalarTower.of_algHom t
  have hjR (z : R) : j (algebraMap R Ω z) = algebraMap R L z :=
    j.apply_symm_apply z
  have : IsAffineHom B.T.toGrp.X.hom := IsClosedSubgroup.isAffineHom B.hm.2.1
  have hbase : scalarLie (conjugated H.levi n) (U.y b) = U'.y b' :=
    (scalarLie_conjugated H.levi n _).trans hy
  exact A.scalar_evaluation_over j B B'
    (scalarCentralizer (conjugated H.levi n) B.j B.hj B'.j B'.hj hbase) n
    (scalarCentralizer_hom_comp (conjugated H.levi n) B.j B.hj B'.j B'.hj hbase)
    hy hj hY hjR hs hc hw hw' c d m hm

include hj hY in
/-- In a degree congruent to one modulo the ordinary scalar period, matching
ordinary evaluations agree on every pair of rationally matched classes. -/
theorem TorusAlignment.scalar_evaluation (hc : Continuous (algebraMap F E))
    (hn : Module.finrank F E ≡ 1 [MOD U.scalarPeriod b])
    (hbase : ∃ n : rationalPoints C'.M, n • H.leviLie (U.y b) = U'.y b')
    (hw : B.Evaluates w χ) (hw' : B'.Evaluates w' χ)
    (c : LeviClasses (U.y b)) (d : LeviClasses (U'.y b'))
    (hm : ∃ m : rationalPoints C'.M, U'.leviPoint b' d = m • H.leviLie (U.leviPoint b c)) :
    w c = w' d := by
  obtain ⟨p, hp⟩ := hbase
  obtain ⟨q, hq⟩ := hm
  exact (hw.pow_eq_of_modEq hn c).symm.trans
    (A.scalar_evaluation_pow j B B' p hp hj hY hc hw hw' c d q hq).symm

end Langlands.Endoscopy.Weighted
