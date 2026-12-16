import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentWedgeSupport
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardPairedCharacter
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingSegmentHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviGKEquiv

/-! # Eigenfunctionals on quotients of decreasing real inductions -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GeneralLinear Langlands.Geometric
open Langlands.LocalFactor.Archimedean LeviTensor RealPrincipalSeriesInfChar
open Langlands.Automorphic.ComplexPlaceParameter RealBlockPosition RealStandardJacquetExponent
open GramFormula (realPositionExponent)
open private ordinary_inclusion from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardPairedCharacter
open private realLieEquiv_single eval_isJacquet from
  Langlands.Representation.Archimedean.RealStandardJacquetExponent
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

private theorem standard_eval_nonzero (ds : List RealBlock)
    (f : Y.Space →ₗ[ℂ] kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    (hn : f ≠ 0) (hk : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) x,
      ∃ y, f y = realStandardRep n ds k (f x)) :
    (kFiniteEval (realStandardModule n ds) 1).comp f ≠ 0 := by
  intro h
  apply hn
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply]
  apply Subtype.ext
  refine eq_zero_of_mem_principalSeries_of_eqOn_unitaryCompact
    (realStandardModule_le_principalSeries n ds (f x).2.1) fun g hg => ?_
  let k : Matrix.unitaryGroup (Fin n) ℝ :=
    ⟨((g : Langlands.GeneralLinear n ℝ) : Matrix (Fin n) (Fin n) ℝ),hg⟩
  have hkg : (Unitary.toUnits k : Langlands.GeneralLinear n ℝ) = g := Units.ext rfl
  obtain ⟨y,hy⟩ := hk k x
  have h1 := LinearMap.congr_fun h y
  rw [LinearMap.comp_apply,hy,kFiniteEval_apply,LinearMap.zero_apply] at h1
  change (f x : Langlands.GeneralLinear n ℝ → ℂ) (1 * Unitary.toUnits k) = 0 at h1
  rwa [one_mul,hkg] at h1

private theorem standard_functional (ds : List RealBlock)
    (f : Y.Space →ₗ[ℂ] kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n))
    (hn : f ≠ 0) (hk : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) x,
      ∃ y, f y = realStandardRep n ds k (f x))
    (hl : ∀ A x, f (Y.lieAction A x) = realStandardLie n ds (complexInclusion (glReal n) A) (f x)) :
    NormalizedFunctional Y.lieAction (fun i => realPositionExponent ds i) := by
  have hf (a b : Fin n) (x : Y.Space) : f (realUnits Y.lieAction a b x) =
      realStandardLie n ds (1 ⊗ₜ[ℝ] Matrix.single a b 1) (f x) := by
    rw [realUnits,hl,← ordinary_inclusion,LieEquiv.apply_symm_apply,realLieEquiv_single]
  have he := eval_isJacquet n ds
  refine ⟨_,standard_eval_nonzero (Y := Y) ds f hn hk,?_,?_⟩
  · intro a x
    rw [LinearMap.comp_apply,hf,LinearMap.comp_apply,(he.2 a (f x)).1]
    simp only [rho,shiftedExponent,add_sub_assoc]
  · intro a b hab x
    rw [LinearMap.comp_apply,hf]
    apply he.1 _ _ (f x)
    intro i j hij
    apply Matrix.single_apply_of_ne
    rintro ⟨rfl,rfl⟩
    exact hab.not_ge hij

variable {B : BlockShape n} {δ : Blocks ℝ B} {s : Fin B.length → ℂ}

private theorem comp_equiv_ne_zero {U V W : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : V ≃ₗ[ℂ] W) (f : U →ₗ[ℂ] V) (hn : f ≠ 0) : e.toLinearMap.comp f ≠ 0 := by
  intro h
  apply hn
  apply LinearMap.ext
  intro x
  apply e.injective
  rw [LinearMap.zero_apply,map_zero]
  exact LinearMap.congr_fun h x

theorem functional_of_induced_map (d : Fin B.length → RealBlock)
    (hδ : ∀ i, (δ i).IsIrreducibleAdmissible) (hd : ∀ i, IsRealLanglandsParameter (δ i) [d i])
    (f : Y.Space →ₗ[ℂ] inducedKFinite δ s) (hf : Y.Intertwines (realInducedPairModule δ s) f)
    (hn : f ≠ 0) : NormalizedFunctional Y.lieAction (fun i => realPositionExponent (realTwistedList d s) i) := by
  let ds := realTwistedList d s
  obtain ⟨e,he⟩ := exists_realInducedEquiv δ s d hδ hd ds rfl
  obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp (symm_mem_coefficientIntertwiners e he)
  refine standard_functional (Y := Y) ds (e.symm.toLinearMap.comp f) ?_ ?_ ?_
  · exact comp_equiv_ne_zero e.symm f hn
  · intro k x
    let a := unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n) k
    refine ⟨Y.groupAction a x,?_⟩
    rw [LinearMap.comp_apply,hf.1,LinearMap.comp_apply,← hk]
    have ha := toUnitaryMatrix_unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n) k
    change toUnitaryMatrix (glReal n) (glReal_mem_maximalCompact_iff n) a = k at ha
    change e.symm.toLinearMap (inducedRep δ s (toUnitaryMatrix (glReal n)
      (glReal_mem_maximalCompact_iff n) a) (f x)) = _
    rw [ha]
  · intro A x
    rw [LinearMap.comp_apply,hf.2,LinearMap.comp_apply]
    exact hl _ _

/-- The normalized eigenvalues in the reversing order occur on every nonzero
quotient of a decreasing discrete series induction. -/
def RealDecreasingFunctional : Prop :=
  ∀ (n : ℕ) (B : BlockShape n) (δ : Blocks ℝ B) (s : Fin B.length → ℂ)
    (d : Fin B.length → RealBlock) (Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair)
    (q : inducedKFinite δ s →ₗ[ℂ] Y.Space),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (δ i) t) →
    (∀ i, IsRealLanglandsParameter (δ i) [d i]) → Antitone (fun i => (s i).re) →
    (realInducedPairModule δ s).Intertwines Y q → Function.Surjective q → Nontrivial Y.Space →
    NormalizedFunctional Y.lieAction (fun i => realPositionExponent
      (realTwistedList (fun j => d (Fin.revPerm⁻¹ j)) (permutedParameter Fin.revPerm s)) i)

theorem realDecreasingFunctional : RealDecreasingFunctional := by
  intro n B δ s d Y q hδ hd hs hq sq hn
  obtain ⟨T,_,hi,p,hp,_⟩ := realDecreasingQuotientHead (Y := Y) hδ hs q hq sq hn
  let f := (LinearMap.range T.val).subtype.comp p
  have hf : Y.Intertwines (realInducedPairModule (permutedBlocks Fin.revPerm δ)
      (permutedParameter Fin.revPerm s)) f := by
    exact ⟨fun k x => congrArg Subtype.val (hp.1.1 k x),fun A x => congrArg Subtype.val (hp.1.2 A x)⟩
  have hne : f ≠ 0 := by
    let : Nontrivial (realReversalImage T).Space := hi.1
    intro h
    apply LinearMap.ne_zero_of_surjective hp.2.1
    exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x)
  exact functional_of_induced_map (Y := Y) (δ := permutedBlocks Fin.revPerm δ)
    (s := permutedParameter Fin.revPerm s) (fun j => d (Fin.revPerm⁻¹ j))
    (fun i => (hδ _).1) (fun i => hd _) f hf hne

#check RealDecreasingFunctional
end Langlands.NormalizedIntertwining.Archimedean.HighestStep
