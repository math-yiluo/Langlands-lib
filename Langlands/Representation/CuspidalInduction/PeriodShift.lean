import Langlands.Representation.CuspidalInduction.ProperConjugate
import Langlands.Representation.CuspidalInduction.CutGerms
import Langlands.Representation.CuspidalInduction.UniformizerPeriod
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination

/-! Integral translations through the split torus in the actual
centralizer. The valuation convention translates by the negative of
the cocharacter. The inverse point gives the positive motion. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}


open AffineRootSystem ValuationBuildingData
open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
variable (h : Actual.ChartData D)
open scoped TensorProduct
open Langlands.BruhatTits

def period (D : ParahoricBuildingData G) (lam : cocharacterLattice D.S) : rationalPoints G :=
  (rationalPoints.map D.centralizer.j (latticeLift D lam))⁻¹

theorem period_action (D : ParahoricBuildingData G) (lam : cocharacterLattice D.S)
    (x : D.Apartment) :
    period D lam • D.apartmentMap x = D.apartmentMap (step D lam +ᵥ x) := by
  unfold period
  rw [inv_smul_eq_iff,D.centralizer_smul_apartmentMap,lattice_translation]
  rw [TensorProduct.neg_tmul,Submodule.Quotient.mk_neg]
  exact congrArg D.apartmentMap (neg_vadd_vadd (step D lam) x).symm

theorem Signs.commutes {v : TranslationSpace D.i} {lam : cocharacterLattice D.S}
    (s : Signs (P := D) v lam) {m : rationalPoints G} (hm : m ∈ middle D.i v) :
    Commute m (period D lam) := by
  apply Commute.inv_right
  rw [latticeLift,through_map,D.centralizer.comp_eq]
  let t := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm
    (SplitTorusValuation.uniformizerUnit F)
  change Commute m (rationalPoints.map D.i
    (rationalPoints.map (CommGroupScheme.groupHom lam) t))
  rw [through_map]
  exact Dynamic.commute_cocharacter_of_mem_centralizer _ (s.levi hm) t

include h in
theorem step_fixed (x : D.Apartment) (v : TranslationSpace D.i)
    {lam : cocharacterLattice D.S} (s : Signs (P := D) v lam)
    {m : rationalPoints G} (hl : m ∈ middle D.i v)
    (fix : m • D.apartmentMap x = D.apartmentMap x)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    m • D.apartmentMap (t • step D lam +ᵥ x) = D.apartmentMap (t • step D lam +ᵥ x) := by
  have ends : m • D.apartmentMap (step D lam +ᵥ x) = D.apartmentMap (step D lam +ᵥ x) := by
    rw [← period_action,← mul_smul,(s.commutes hl).eq,mul_smul,fix]
  have along := Actual.interpolation h m 1 x (step D lam +ᵥ x) x (step D lam +ᵥ x)
    (by rw [one_smul];exact fix) (by rw [one_smul];exact ends) ht
  rw [one_smul,AffineMap.lineMap_apply,vadd_vsub] at along
  exact along

theorem Signs.root_sign {v : TranslationSpace D.i} {lam : cocharacterLattice D.S}
    (s : Signs (P := D) v lam) (a : relativeRoots D.i) :
    SignType.sign (rootForm D.i a v) = SignType.sign (rootForm D.i a (step D lam)) := by
  rw [step_form]
  rcases lt_trichotomy (rootForm D.i a v) 0 with n|e|p
  · rw [sign_neg n,sign_neg (by exact_mod_cast (s a).2.mpr n :
      (latticePairing D.S a.val lam : ℝ) < 0)]
  · have z : latticePairing D.S a.val lam = 0 := le_antisymm
      (le_of_not_gt fun t => ne_of_gt ((s a).1.mp t) e)
      (le_of_not_gt fun t => ne_of_lt ((s a).2.mp t) e)
    rw [e,z,Int.cast_zero]
  rw [sign_pos p,sign_pos (by exact_mod_cast (s a).1.mpr p :
      0 < (latticePairing D.S a.val lam : ℝ))]

end CuspidalInduction.RootMotion
