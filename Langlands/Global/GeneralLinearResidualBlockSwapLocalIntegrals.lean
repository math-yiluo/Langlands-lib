import Langlands.Global.GeneralLinearResidualBlockSwapEulerProduct

/-! # Local additive integrals for the adelic block-swap formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.GeneralLinear (twoBlockWeight)
open Langlands.Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u uQ

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairBoundaryNonvanishing (partialEulerFactor)
open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion
open RankinSelbergGlobal (rectangleMeasure)

private theorem hasSum_of_addSubgroup_invariant {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd G] (H : AddSubgroup G) [Countable (G ⧸ H)]
    (haar : Measure G) [haar.IsAddLeftInvariant] (hH : MeasurableSet (H : Set G))
    (hhaar : haar (H : Set G) = 1) {f : G → ℂ} (hf : Integrable f haar)
    (hinv : ∀ x z, z ∈ H → f (x + z) = f x) :
    HasSum (fun q : G ⧸ H => f (Quotient.out q)) (∫ x, f x ∂haar) := by
  let cell (q : G ⧸ H) : Set G := {x | QuotientAddGroup.mk x = q}
  have hpre (q : G ⧸ H) :
      cell q = (fun x => -Quotient.out q + x) ⁻¹' (H : Set G) := by
    ext x
    change (QuotientAddGroup.mk x : G ⧸ H) = q ↔ -Quotient.out q + x ∈ H
    have hq : (QuotientAddGroup.mk (Quotient.out q) : G ⧸ H) = q := Quotient.out_eq q
    rw [← QuotientAddGroup.eq, hq, eq_comm]
  have hmeas (q : G ⧸ H) : MeasurableSet (cell q) := by
    rw [hpre]
    exact measurable_const_add _ hH
  have hdis : Pairwise (fun q q' => Disjoint (cell q) (cell q')) := by
    intro q q' hne
    exact Set.disjoint_left.mpr fun _ h h' => hne (h.symm.trans h')
  have hunion : (⋃ q, cell q) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨QuotientAddGroup.mk x, rfl⟩
  have hsum := hasSum_integral_iUnion («μ» := haar) (f := f) hmeas hdis hf.integrableOn
  rw [hunion, setIntegral_univ] at hsum
  have hint (q : G ⧸ H) : ∫ x in cell q, f x ∂haar = f (Quotient.out q) := by
    have himage : cell q = (Quotient.out q + ·) '' (H : Set G) := by
      rw [hpre]
      ext x
      constructor
      · intro hx
        exact ⟨-Quotient.out q + x, hx, add_neg_cancel_left _ _⟩
      · rintro ⟨z, hz, rfl⟩
        simpa only [Set.mem_preimage, neg_add_cancel_left] using hz
    rw [himage, (measurePreserving_add_left haar (Quotient.out q)).setIntegral_image_emb
      (measurableEmbedding_addLeft _) f _]
    rw [setIntegral_congr_fun hH (fun z hz => hinv (Quotient.out q) z hz), setIntegral_const,
      measureReal_def, hhaar, ENNReal.toReal_one, one_smul]
  simpa only [hint] using hsum

variable {F : Type u} [Field F] [NumberField F]

local notation "LocalMat" v:max r:max t:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "Integers" v:max r:max t:max =>
  Shahidi.integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1)

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v

private def localBlockSwapCompacts (r t : ℕ) (v : FinitePlace F) :
    TopologicalSpace.PositiveCompacts (LocalMat v r t) where
  carrier := Integers v r t
  isCompact' := by
    have h : (Integers v r t : Set (LocalMat v r t)) =
        Set.pi Set.univ (fun _ => Set.pi Set.univ
          (fun _ => (v.adicCompletionIntegers F : Set (FiniteCompletion F v)))) := by
      ext y
      rw [SetLike.mem_coe, mem_integralMatrices_iff r t v y]
      exact ⟨fun hy i _ j _ => hy i j, fun hy i j => hy i (Set.mem_univ _) j (Set.mem_univ _)⟩
    rw [h]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_adicCompletionIntegers F v
  interior_nonempty' := by
    rw [(isOpen_integralMatrices r t v).interior_eq]
    exact ⟨0, (Integers v r t).zero_mem⟩

/-- Local additive Haar on block matrices, with the integral matrices of volume one. -/
def localBlockSwapMeasure (r t : ℕ) (v : FinitePlace F) : Measure (LocalMat v r t) :=
  Measure.addHaarMeasure (localBlockSwapCompacts r t v)

instance (r t : ℕ) (v : FinitePlace F) : (localBlockSwapMeasure r t v).IsAddHaarMeasure := by
  unfold localBlockSwapMeasure
  infer_instance

theorem localBlockSwapMeasure_integralMatrices (r t : ℕ) (v : FinitePlace F) :
    localBlockSwapMeasure r t v (Integers v r t : Set (LocalMat v r t)) = 1 :=
  Measure.addHaarMeasure_self

/-- With the volume-one normalization, a local kernel invariant under integral
translations has coset sum equal to its additive integral. -/
theorem hasSum_localBlockSwapCosets {r t : ℕ} (v : FinitePlace F) {k : LocalMat v r t → ℂ}
    (hk : Integrable k (localBlockSwapMeasure r t v))
    (hinv : ∀ X Y : LocalMat v r t, (∀ i j, Y i j ∈ v.adicCompletionIntegers F) →
      k (X + Y) = k X) :
    HasSum (fun y : LocalQuotient r t v => k (Quotient.out y))
      (∫ Y, k Y ∂localBlockSwapMeasure r t v) :=
  hasSum_of_addSubgroup_invariant (Integers v r t) (localBlockSwapMeasure r t v)
    (isOpen_integralMatrices r t v).measurableSet (localBlockSwapMeasure_integralMatrices r t v) hk
    (fun X Y hY => hinv X Y ((mem_integralMatrices_iff r t v Y).1 hY))

variable [CompactSpace (AdeleQuotient F)] {n r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  (D : CuspidalSpectralPresentation.{u, uQ} T) (D' : CuspidalSpectralPresentation.{u, uQ} T')
  {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)

private local instance : IsAffine (GLG).X.left := isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance : Smooth (GLG).X.hom := smoothStatement (Fin n) (CommRingCat.of F)
private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩

set_option maxHeartbeats 850000 in
/-- The partial Euler product formula with the local factors given by additive Haar integrals. -/
theorem intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul_of_localIntegrals
    (hab : (r + 1) + (t + 1) = n) (hba : (t + 1) + (r + 1) = n)
    {P U V : GroupScheme (Spec (CommRingCat.of F))}
    {p : P ⟶ GLG} (iU : U ⟶ P) (j : V ⟶ GLG)
    [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
    [IsAffine V.X.left] [IsClosedImmersion j.hom.hom.left]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hK : IsIwasawaCompact p K)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hab))
    (hV : SubgroupFunctor.range j =
      blockUnipotent (Fin n) (CommRingCat.of F) (twoBlockWeight hba)) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re →
      ∀ (φ : AdelicGroupPoints F GLG → ℂ) (lam : ComplexCharacterParameter F P)
        (g : AdelicGroupPoints F GLG)
        (k : (v : {v : FinitePlace F // v ∉ S}) → LocalMat v.1 r t → ℂ),
        let f := blockSwapMatrixIntegrand hab hK hba φ lam g
        Integrable f (rectangleMeasure F (t + 1) (r + 1)) →
        (∀ v, Integrable (k v) (localBlockSwapMeasure r t v.1)) →
        (∀ v (X Y : LocalMat v.1 r t), (∀ i j, Y i j ∈ v.1.adicCompletionIntegers F) →
          k v (X + Y) = k v X) →
        (∀ v, ∫ X, k v X ∂localBlockSwapMeasure r t v.1 =
          partialEulerFactor D D' hD hD' v s / partialEulerFactor D D' hD hD' v (s + 1)) →
        (∀ v (Y : LocalMat v.1 r t) (Z : Mat),
          (∀ i j, matrixComponent v.1 Z i j ∈ v.1.adicCompletionIntegers F) →
          f (localMatrix v.1 Y + Z) = k v Y * f Z) →
        hK.intertwiningIntegral iU j (blockSwapPoint (F := F) hab) φ lam g =
          partialBlockSwapScalar D D' hD hD' s *
            ∫ X in integralOutside F r t S, f X ∂rectangleMeasure F (t + 1) (r + 1) := by
  obtain ⟨σ, hσ⟩ :=
    intertwiningIntegral_blockSwap_eq_partialBlockSwapScalar_mul D D' hD hD'
      hab hba iU j hK hU hV
  refine ⟨σ, ?_⟩
  intro s hs φ lam g k f hf hk hinv hvalue hfac
  refine hσ s hs φ lam g (fun v y => k v (Quotient.out y)) hf (fun v => ?_) ?_
  · rw [← hvalue v]
    exact hasSum_localBlockSwapCosets v.1 (hk v) (hinv v)
  · exact fun v y Z hZ => hfac v (Quotient.out y) Z hZ

end Langlands.Global.GeneralLinearResidual
