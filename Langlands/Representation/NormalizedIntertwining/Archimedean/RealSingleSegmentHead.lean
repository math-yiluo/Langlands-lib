import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentCohomology
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDecreasingSegmentHead

/-! # A simple quotient criterion for cohomology of a segment line -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open Langlands.GeneralLinear Langlands.Geometric Langlands.Archimedean.Kostant
open Langlands.Algebra Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open VoganThetaParabolic JacquetTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open Langlands.LocalFactor.Archimedean
open Langlands.Classification.SegmentProductCuspidalEmbedding
namespace SingleTranslation
open scoped TensorProduct
open private factorThroughSimple from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentProjectedSubquotient

section
variable {n : ℕ} {X L Y : ModuleRep.{0,0,0} (glReal n).harishChandraPair}

private theorem isoHead (hX : IsIrreducibleGKModule X.groupAction X.lieAction)
    (f : Y.Space →ₗ[ℂ] X.Space) (hf : Y.Intertwines X f) (hn : f ≠ 0)
    (π : Y.Space →ₗ[ℂ] L.Space) (hπ : RealSegmentHeadMap (Y := Y) (L := L) π)
    (hl : Nontrivial L.Space) :
    ∃ T : X.Space →ₗ[ℂ] L.Space, X.Intertwines L T ∧ Function.Bijective T := by
  refine factorThroughSimple (A := X) (W := Y) (Y := L) f π hf hπ.1 hπ.2.1 hX hl
    (hπ.2.2 _ ?_ ?_ (mt LinearMap.ker_eq_top.mp hn))
  · intro k y hy
    rw [LinearMap.mem_ker,hf.1,LinearMap.mem_ker.mp hy,map_zero]
  · intro a y hy
    change f (Y.lieAction a y) = 0
    rw [hf.2,LinearMap.mem_ker.mp hy,map_zero]

private theorem simpleBlock (J : Block ℝ n) (h : J.IsIrreducibleAdmissible) :
    IsIrreducibleGKModule (realBlockPairModule J).groupAction (realBlockPairModule J).lieAction := by
  refine ⟨h.1.1,fun U hk hl => h.1.2 U ?_ ?_⟩
  · intro g y hy
    rw [← toUnitaryMatrix_unitaryMatrixToMaximalCompact (glReal n) (glReal_mem_maximalCompact_iff n) g]
    exact hk _ y hy
  intro a y hy
  induction a using TensorProduct.inductionOn with
  | tmul z x =>
    have hx : x ∈ (glReal n).lieAlgebra := by rw [(generalLinearStructure n).1.2.2.2]; trivial
    exact hl (z ⊗ₜ[ℝ] (⟨x,hx⟩ : (glReal n).lieAlgebra)) y hy
  | add x y' hx hy' => rw [map_add,LinearMap.add_apply]; exact U.add_mem hx hy'

private theorem transport (Q : VoganThetaParabolic (glReal n)) (W : ModuleRep.{0,0,0} Q.parabolicPair)
    (h : IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree W X)
    (t : X.Space →ₗ[ℂ] Y.Space) (ht : X.Intertwines Y t) (hb : Function.Bijective t) :
    IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree W Y := by
  obtain ⟨C,a,ha,I,Z,hi,hz,p,hp,hk,hg,hl⟩ := h
  refine ⟨C,a,ha,I,Z,hi,hz,t.comp p,hb.2.comp hp,?_,?_,?_⟩
  · rw [← hk]
    ext x
    exact ⟨fun hx => hb.1 ((LinearMap.mem_ker.mp hx).trans (map_zero t).symm),
      fun hx => (congrArg t (LinearMap.mem_ker.mp hx)).trans (map_zero t)⟩
  · intro k x
    obtain ⟨hx,he⟩ := hg k x
    exact ⟨hx,(congrArg t he).trans (ht.1 k _)⟩
  · intro A x
    obtain ⟨hx,he⟩ := hl A x
    exact ⟨hx,(congrArg t he).trans (ht.2 A _)⟩
end

/-- The standard module with the $k+1$ centered exponents in descending order. -/
abbrev descending (k : ℕ) (δ : Block ℝ 2) :=
  realInducedPairModule (B := repeatedShape k 2 (by decide) (Nat.mul_two (k+1))) (fun _ => δ)
    (fun i => ((-(k : ℝ)/2 + k - (i : ℕ) : ℝ) : ℂ))

variable (k : ℕ) (δ : Block ℝ 2) (d : ComplexCharacterData)
local notation "r" => (k+1)
local notation "B" => shape (Nat.succ_pos k)
local notation "c" => segmentDiagonal k 0 d
local notation "e" => mergedComplexLeviGrade r
local notation "σ" => mergedComplexLeviPairing r
local notation "hσ" => mergedComplexLeviPairing_involutive r

private theorem identify (J : Block ℝ (r+r)) (hδ : δ.IsIrreducibleAdmissible)
    (hd : ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
    (hJ : IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2))
    (X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair)
    (hX : IsIrreducibleGKModule X.groupAction X.lieAction)
    (f : (descending k δ).Space →ₗ[ℂ] X.Space) (hf : (descending k δ).Intertwines X f) (hn : f ≠ 0) :
    ∃ t : X.Space →ₗ[ℂ] J.KFinite, X.Intertwines (realBlockPairModule J) t ∧ Function.Bijective t := by
  let R := repeatedShape k 2 (by decide) (Nat.mul_two (k+1))
  let τ : Blocks ℝ R := fun _ => δ
  let s : Fin R.length → ℂ := fun i => ((-(k : ℝ)/2 + k - (i : ℕ) : ℝ) : ℂ)
  have hs : Antitone fun i => (s i).re := by
    intro i l h
    simp only [s,Complex.ofReal_re]
    exact sub_le_sub_left (Nat.cast_le.mpr (show i.val ≤ l.val from h)) _
  have hτ : ∀ i, (τ i).IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem (τ i) t :=
    fun _ => ⟨hδ,hd⟩
  obtain ⟨P,hP,hreg⟩ := (langlandsQuotientImage.1 1 _ R τ hτ s hs).1
  have hT : IsNormalizedValue realParameterSystem 1 Fin.revPerm τ s (P.value s) := ⟨P,hP,hreg,rfl⟩
  obtain ⟨hl,hπ⟩ := realReversalImage_head hτ hs hT
  let π := (P.value s).val.rangeRestrict
  let M := realReversalImage (P.value s)
  obtain ⟨a,ha,ba⟩ := isoHead (X := X) (Y := descending k δ) (L := M) hX f hf hn π hπ hl
  obtain ⟨hj,q,hq,sq⟩ := hJ
  have hq' : (descending k δ).Intertwines (realBlockPairModule J) q := by
    obtain ⟨hk,hlie⟩ := mem_coefficientIntertwiners.mp hq
    exact ⟨fun u x => hk _ x,fun A x => hlie _ x⟩
  have : Nontrivial J.KFinite := hj.1.1
  obtain ⟨b,hb,bb⟩ := isoHead (X := realBlockPairModule J) (Y := descending k δ) (L := M)
    (simpleBlock J hj) q hq' (LinearMap.ne_zero_of_surjective sq) π hπ hl
  let u := LinearEquiv.ofBijective b bb
  have hi : M.Intertwines (realBlockPairModule J) u.symm.toLinearMap := by
    constructor
    · intro g x
      apply bb.1
      exact (u.apply_symm_apply _).trans ((congrArg _ (u.apply_symm_apply x).symm).trans
        (hb.1 g (u.symm x)).symm)
    · intro A x
      apply bb.1
      exact (u.apply_symm_apply _).trans ((congrArg _ (u.apply_symm_apply x).symm).trans
        (hb.2 A (u.symm x)).symm)
  exact ⟨_,hi.comp ha,u.symm.bijective.comp ba⟩

/-- The required irreducibility and nonzero map for cohomology in the middle
compact degree. The source of the map is the descending induction. -/
def RealSingleSegmentHead : Prop :=
  δ.IsIrreducibleAdmissible → IsRealLanglandsParameter δ [.induced d] →
  IsRealUnitaryDiscreteBlock (.induced d) →
  ∀ (Q : VoganThetaParabolic (glReal (r+r))) (W : ModuleRep.{0,0,0} Q.parabolicPair),
    (∀ A, A ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ A).BlockTriangular (OrderDual.toDual ∘ e)) →
    (∀ A : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection A)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ A.val)) →
    Nonempty (W.Space ≃ₗ[ℂ] ℂ) → (∀ A x, W.lieAction A x = realFlagTrace B c σ hσ A.val • x) →
    ∀ X : ModuleRep.{0,0,0} (glReal (r+r)).harishChandraPair,
      IsCohomologicallyInducedFromTwist Q.coinductionMap Q.zuckermanMap Q.degree W X →
      HasSpecifiedInfinitesimalCharacter (glReal (r+r)) X.lieAction
        (realPairedNormalizedCharacter σ hσ (fun i => c (blockIndex B i) - rho (r+r) i)) →
      IsIrreducibleGKModule X.groupAction X.lieAction ∧
      ∃ f : (descending k δ).Space →ₗ[ℂ] X.Space, (descending k δ).Intertwines X f ∧ f ≠ 0

/-- The simple quotient criterion suffices for the diagram at the point. -/
def RealSingleSegmentHeadReduction : Prop :=
  (∀ k δ d, RealSingleSegmentHead k δ d) → DiscreteSeriesSegmentDiagramAtPointStatement

theorem realSingleSegmentInduction_of_head (h : ∀ k δ d, RealSingleSegmentHead k δ d) :
    RealSingleSegmentInduction := by
  intro l τ J u hτ hp hu hJ
  dsimp only
  intro F D hF hP hl ha
  obtain ⟨X,hX,hχ⟩ := realSingleSegmentCohomology l u F D F.degree hF hP hl ha
  obtain ⟨hi,f,hf,hn⟩ := h l τ u hτ hp hu F D hF hP hl ha X hX hχ
  have hd : ∃ t, IsDiscreteSeriesBlock realParameterSystem τ t :=
    ⟨_,RealBlock.induced u,hp,hu,rfl⟩
  obtain ⟨t,ht,hb⟩ := identify l τ J hτ hd hJ X hi f hf hn
  exact transport (Y := realBlockPairModule J) F D hX t ht hb

theorem realSingleSegmentHeadReduction : RealSingleSegmentHeadReduction :=
  fun h => realSingleSegmentInductionReduction (realSingleSegmentInduction_of_head h)

#check RealSingleSegmentHead
#check RealSingleSegmentHeadReduction
end SingleTranslation
end Langlands.NormalizedIntertwining.Archimedean
