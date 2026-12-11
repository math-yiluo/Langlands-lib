import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.SubgroupFunctor.OpenEquality
import Langlands.Shimura.PEL.HarrisKottwitzRegularCentralizerTorus

/-! # The real maximal torus of a regular Harris similitude -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount

private theorem isMaximalTorus_of_pointCentralizer {k : Type} [Field k]
    {L : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {j : T.toGrp ⟶ L}
    (z : rationalPoints L) (hT : IsTorus T.toGrp) (hclosed : IsClosedSubgroup j)
    (hj : (L.pointCentralizer z).IsRepresentedBy j) : IsMaximalTorus j := by
  refine ⟨hT, hclosed, ?_⟩
  intro T' j' f _ hclosed' hf
  have hle : SubgroupFunctor.range j ≤ SubgroupFunctor.range j' := by
    intro U y hy
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp hy
    refine SubgroupFunctor.mem_range.mpr ⟨u ≫ f.hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, hf, hu]
  have hb : SubgroupFunctor.range j' = L.pointCentralizer z :=
    range_eq_pointCentralizer L (j := j') z (hj.2 ▸ hle)
  let : Mono j.hom.hom := hj.1
  let : IsClosedImmersion j'.hom.hom.left := hclosed'
  let : Mono j'.hom.hom := Over.mono_of_mono_left _
  exact SubgroupFunctor.isIso_factor_of_range_eq j j' f hf (hj.2.trans hb.symm)

private theorem exists_maximalTorus_baseChange {k F : Type} [Field k] [Field F] [Algebra k F]
    {L : GroupScheme (Spec (CommRingCat.of k))} (z : rationalPoints L)
    (H : SubgroupFunctor.ClosedRepresentative (L.pointCentralizer z)) (hH : IsTorus H.group) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ baseChanged k F L),
      IsMaximalTorus j ∧
      SubgroupFunctor.range j = (baseChanged k F L).pointCentralizer
        (baseChangeBasePoint (baseMap k F) L z) ∧
      ∃ t : rationalPoints T.toGrp, rationalPoints.map j t = baseChangeBasePoint (baseMap k F) L z := by
  let f := baseMap k F
  let x := baseChangeBasePoint f L z
  have hT := hH.baseChange (K := F)
  let T : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { (GroupScheme.baseChange f).obj H.group with comm := hT.isCommMonObj }
  let j : T.toGrp ⟶ baseChanged k F L := (GroupScheme.baseChange f).map H.hom
  have hRep : ((baseChanged k F L).pointCentralizer x).IsRepresentedBy j :=
    (pointCentralizer_baseChange L f z) ▸ H.represents.baseChange f
  let U := 𝟙_ (Over (Spec (CommRingCat.of F)))
  have hU : toUnit U = 𝟙 U := toUnit_unique (toUnit U) (𝟙 U)
  have hx : x ∈ (SubgroupFunctor.range j).carrier (𝟙_ (Over (Spec (CommRingCat.of F)))) := by
    rw [hRep.2, mem_pointCentralizer, hU, Category.id_comp]
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp hx
  exact ⟨T, j, isMaximalTorus_of_pointCentralizer x hT (H.closed.baseChange f) hRep, hRep.2, t, ht⟩

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gℝ" => baseChanged ℚ ℝ G
local notation "realSection" => baseChangeBasePoint (baseMap ℚ ℝ) G

omit [IsScalarTower E K A] in
private theorem realSection_affinePoint (gamma : (σ).similitudes) :
    D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
      (baseChangeCoeffEquiv ℚ ℝ G (realSection (rationalSchemePoint D gamma))) =
        (σ).diagonalPoints ℝ gamma := by
  rw [← rationalExtend_eq_baseChangeBasePoint, baseChangeCoeffEquiv_rationalExtend]
  let a : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ ℝ := CommAlgCat.ofHom (Algebra.ofId ℚ ℝ)
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)
  let x := (σ).diagonalPoints ℚ gamma
  have hx : rationalCoeffEquiv ℚ G (rationalSchemePoint D gamma) = e.symm x :=
    (rationalCoeffEquiv ℚ G).apply_symm_apply (e.symm x)
  rw [hx]
  exact (D.rationalAffinePointsEquiv_naturality a (e.symm x)).trans
    ((congrArg ((σ).baseChangeMap a) (e.apply_symm_apply x)).trans
      ((σ).pointsMap_diagonalPoints a.hom gamma))

/-- The real centralizer of the real extension of a regular rational similitude
is a maximal torus containing that similitude. -/
def RegularRealMaximalTorusStatement {E K A : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (_C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : Prop :=
  ∀ (gamma : D.rationalInvolution.similitudes), IsRegularRational D gamma →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))
      (j : T.toGrp ⟶ baseChanged ℚ ℝ D.rationalGroupScheme),
      IsMaximalTorus j ∧
      SubgroupFunctor.range j = (baseChanged ℚ ℝ D.rationalGroupScheme).pointCentralizer
        (baseChangeBasePoint (baseMap ℚ ℝ) D.rationalGroupScheme (rationalSchemePoint D gamma)) ∧
      ∃ t : rationalPoints T.toGrp,
        D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
          (baseChangeCoeffEquiv ℚ ℝ D.rationalGroupScheme (rationalPoints.map j t)) =
            D.rationalInvolution.diagonalPoints ℝ gamma

/-- A larger torus containing the point centralizer commutes with the point,
so it is already contained in the point centralizer. -/
theorem regularRealMaximalTorus : RegularRealMaximalTorusStatement D C := by
  intro gamma hgamma
  obtain ⟨T, j, hj, hrep, t, ht⟩ := exists_maximalTorus_baseChange (F := ℝ)
    (rationalSchemePoint D gamma) (rationalCentralizer D gamma)
    (regularRationalCentralizerTorus D C gamma hgamma)
  exact ⟨T, j, hj, hrep, t,
    (congrArg (fun x : rationalPoints Gℝ => D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
      (baseChangeCoeffEquiv ℚ ℝ G x)) ht).trans (realSection_affinePoint D gamma)⟩

end Langlands.Shimura.PEL.KottwitzPointCount
