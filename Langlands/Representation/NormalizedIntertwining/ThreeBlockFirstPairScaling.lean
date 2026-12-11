import Langlands.Representation.NormalizedIntertwining.ScaledStageRelations
import Langlands.Representation.NormalizedIntertwining.RefinedLocalImage
import Langlands.Representation.NormalizedIntertwining.IdentityPresentation
import Langlands.Representation.Shahidi.JacquetStagesFactorEvaluation
import Langlands.Representation.Shahidi.ThreeBlockSwapPermutations

/-!
# A scaled first-pair swap with a spectator block

For three blocks in the bracketing `(AB)C`, induce a scaled swap of `A` and
`B` with the identity presentation on `C`. A factorization of the scaled
pair value then induces a factorization of the flattened value.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uF uV

section Factors

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ i, Blocks.{uF, uV} T (S i)) (σ : ∀ i, Equiv.Perm (Fin (S i).length))
  (Q : ∀ i, RationalFamily (δ i) (permutedBlocks (σ i) (δ i)) id (permutedParameter (σ i)))
  (v : ∀ i, Fin (S i).length → ℂ) (K : Blocks.{uF, max uF uV} T B)

set_option maxHeartbeats 4000000 in
/-- Factorizations of the inner values through `K i` give a factorization of
the flattened value through induction of `K`. -/
theorem stagesFamily_value_factors
    (d : ∀ i, letI := T.topology
      (innerBlocks T B S δ v i).representation.IntertwiningMap (K i).representation)
    (j : ∀ i, letI := T.topology
      (K i).representation.IntertwiningMap
        (innerBlocks T B (blockDiagonalRefinement B S σ) (fun g => permutedBlocks (σ g) (δ g))
          (fun g => permutedParameter (σ g) (v g)) i).representation)
    (h : ∀ i, (Q i).value (v i) = (j i).comp (d i)) :
    letI := T.topology
    let s := flatParameter B S v
    let π := Parabolic.flattenedSmoothFamily F T B S δ
    let τ := blockDiagonalPermutation B S σ
    ∃ (d' : (induced T (B.flatten S) π s).representation.IntertwiningMap
        (induced T B K 0).representation)
      (j' : (induced T B K 0).representation.IntertwiningMap
        (induced T (permutedShape (B.flatten S) τ) (permutedBlocks τ π)
          (permutedParameter τ s)).representation),
      (stagesFamily T B S δ σ Q).value s = j'.comp d' := by
  let := T.topology
  let A := innerBlocks T B S δ v
  let A' := innerBlocks T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
  let E := coarseStagesEquiv T B S δ v
  let E' := (coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))).trans
      (blockDiagonalTargetCast T B S δ σ v)
  let D := inducedBlockMap (B := B) (π := A) (π' := K) d 0
  let J := inducedBlockMap (B := B) (π := K) (π' := A') j 0
  refine ⟨D.comp E.symm.toIntertwiningMap, E'.toIntertwiningMap.comp J, ?_⟩
  apply DFunLike.ext
  intro y
  let x := E.symm y
  have hx : E x = y := E.apply_symm_apply y
  rw [← hx, stagesFamily_value, stagesOperator_flat T B S δ σ v
    (fun u i => (Q i).value (u i))]
  change E' (inducedBlockMap (B := B) (π := A) (π' := A')
    (fun i => (Q i).value (v i)) 0 x) = E' (J (D (E.symm (E x))))
  rw [E.symm_apply_apply, show (fun i => (Q i).value (v i)) = fun i => (j i).comp (d i)
    from funext h]
  exact congrArg E' (inducedBlockMap_comp T d j 0 x)

end Factors

section FirstPair

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)

local notation "T" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T).topology
local notation "D" => Shahidi.twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "S" => Parabolic.rightRefinement a b c ha hb hc
local notation "σs" => Shahidi.firstPairSwapFamily a b c ha hb hc

private abbrev finTwoCases {A : Fin 2 → Sort*} (x : A 0) (y : A 1) (i : Fin 2) : A i :=
  Fin.cases (motive := A) x
    (Fin.cases (motive := fun j : Fin 1 => A j.succ) y finZeroElim) i

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2000000 in
/-- In the right bracketing, the two inner lists are the pair and the singleton. -/
def firstPairStageBlocks
    (J : Blocks.{uF, max uF uV} T (Shahidi.twoBlocks a b ha hb))
    (C : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c F.Carrier)) :
    ∀ i : Fin 2, Blocks.{uF, max uF uV} T (S i) := by
  refine Fin.cases (motive := fun i => Blocks.{uF, max uF uV} T (S i)) J ?_
  · refine Fin.cases (motive := fun i : Fin 1 => Blocks.{uF, max uF uV} T (S i.succ))
      ?_ finZeroElim
    change Blocks.{uF, max uF uV} T (oneBlock c hc)
    exact fun _ => C

/-- The two inner parameters of the right bracketing. -/
abbrev firstPairStageParameter (t : Fin 2 → ℂ) (w : ℂ) : ∀ i, Fin (S i).length → ℂ :=
  Fin.cases (motive := fun i => Fin (S i).length → ℂ) t
    (Fin.cases (motive := fun i : Fin 1 => Fin (S i.succ).length → ℂ) (fun _ => w) finZeroElim)

abbrev firstPairStageScalar (g : (Fin 2 → ℂ) → ℂ)
    (v : Fin ((D).flatten S).length → ℂ) : ℂ :=
  g (unflatParameter D S v 0)

set_option maxHeartbeats 2000000 in
private theorem firstPairStage_scaledRelation
    (δ : ∀ i, Blocks.{uF, max uF uV} T (S i))
    (P Q : ∀ i, RationalFamily (δ i) (permutedBlocks (σs i) (δ i)) id (permutedParameter (σs i)))
    (gs : ∀ i, (Fin (S i).length → ℂ) → ℂ)
    (g : (Fin 2 → ℂ) → ℂ)
    (h : ∀ i v, (P i).denAt v • (Q i).num v = ((Q i).denAt v * gs i v) • (P i).num v)
    (hg : ∀ x, (∏ i, gs i (unflatParameter D S x i)) = firstPairStageScalar ha hb hc g x)
    (x : Fin ((D).flatten S).length → ℂ) :
    (stagesFamily T D S δ σs P).denAt x • (stagesFamily T D S δ σs Q).num x =
      ((stagesFamily T D S δ σs Q).denAt x * firstPairStageScalar ha hb hc g x) •
        (stagesFamily T D S δ σs P).num x :=
  (scaledStagesRelation.{uF, max uF uV} T D S δ σs P Q gs h x).trans
    (congrArg (fun z : ℂ => ((stagesFamily T D S δ σs Q).denAt x * z) •
      (stagesFamily T D S δ σs P).num x) (hg x))

private theorem value_factors_through_equiv
    {G U V W : Type*} [Monoid G]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : Representation ℂ G U} {B : Representation ℂ G V} {C : Representation ℂ G W}
    (f : A.IntertwiningMap C) (e : A.Equiv B) :
    f = (f.comp e.symm.toIntertwiningMap).comp e.toIntertwiningMap := by
  apply DFunLike.ext
  intro x
  exact congrArg f (e.symm_apply_apply x).symm

set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
/-- Stage the actual scaled pair presentation with the identity presentation
of the spectator. The scaled value factors through the product of the
specified intermediate block and the twisted spectator. -/
theorem exists_scaledFirstPairStage
    {J : Blocks.{uF, max uF uV} T (Shahidi.twoBlocks a b ha hb)}
    {C : letI := (T).topology; SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear c F.Carrier)}
    (hJ : ∀ i : Fin 2, letI := (T).topology
      Representation.IsIrreducible (J i).representation ∧ (J i).IsAdmissible)
    (hC : letI := (T).topology; Representation.IsIrreducible C.representation ∧ C.IsAdmissible)
    (P Q : RationalFamily J (permutedBlocks (Equiv.swap 0 1) J) id
      (permutedParameter (Equiv.swap 0 1)))
    (hP : IsNormalizedPresentation F ψ ν (Equiv.swap 0 1) J P)
    (t : Fin 2 → ℂ) (w : ℂ) (hQ : Q.IsRegularAt t)
    (g : (Fin 2 → ℂ) → ℂ)
    (hscale : ∀ v, P.denAt v • Q.num v = (Q.denAt v * g v) • P.num v)
    (E : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (a + b) F.Carrier))
    (d : (induced T _ J t).representation.IntertwiningMap E.representation)
    (j : E.representation.IntertwiningMap (induced T _ (permutedBlocks (Equiv.swap 0 1) J)
      (permutedParameter (Equiv.swap 0 1) t)).representation)
    (hfactor : Q.value t = j.comp d) :
    let δ := firstPairStageBlocks ha hb hc J C
    let π := Parabolic.flattenedSmoothFamily F T D S δ
    let τ := blockDiagonalPermutation D S σs
    let s := flatParameter D S (firstPairStageParameter ha hb hc t w)
    let Cw := C.twist ((T).determinantComplexPower c w) ((T).isOpen_ker_determinantComplexPower c w)
    let X := induced T D (Parabolic.pairSmoothFamily T E Cw) 0
    ∃ P' Q' : RationalFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsNormalizedPresentation F ψ ν τ π P' ∧ Q'.IsRegularAt s ∧
      (∀ v, P'.denAt v • Q'.num v = (Q'.denAt v * firstPairStageScalar ha hb hc g v) • P'.num v) ∧
      ∃ (d' : (induced T ((D).flatten S) π s).representation.IntertwiningMap X.representation)
        (j' : X.representation.IntertwiningMap
          (induced T (permutedShape ((D).flatten S) τ) (permutedBlocks τ π)
            (permutedParameter τ s)).representation),
        Q'.value s = j'.comp d' := by
  intro δ π τ s Cw X
  let u := firstPairStageParameter ha hb hc t w
  have hid : σs 1 = 1 := rfl
  obtain ⟨I, hI, hIreg⟩ := exists_identity_presentation (ν := ν) (π := δ 1)
    unnormalizedPresentationExistence_proof.{uF, uV} (fun _ => hC) (σs 1) hid
  let Family (i : Fin 2) :=
    RationalFamily (δ i) (permutedBlocks (σs i) (δ i)) id (permutedParameter (σs i))
  let PP : ∀ i, Family i := finTwoCases (A := Family) P I
  let QQ : ∀ i, Family i := finTwoCases (A := Family) Q I
  let gs : ∀ i, (Fin (S i).length → ℂ) → ℂ :=
    finTwoCases (A := fun i => (Fin (S i).length → ℂ) → ℂ) g (fun _ => 1)
  have hδ : ∀ i k, Representation.IsIrreducible (δ i k).representation ∧ (δ i k).IsAdmissible :=
    finTwoCases (A := fun i => ∀ k, Representation.IsIrreducible (δ i k).representation ∧
      (δ i k).IsAdmissible) hJ (fun _ => hC)
  have hPP : ∀ i, IsNormalizedPresentation F ψ ν (σs i) (δ i) (PP i) :=
    finTwoCases (A := fun i => IsNormalizedPresentation F ψ ν (σs i) (δ i) (PP i)) hP hI
  have hQQ : ∀ i, (QQ i).IsRegularAt (u i) :=
    finTwoCases (A := fun i => (QQ i).IsRegularAt (u i)) hQ (hIreg (u 1)).1
  have hIscale (x) : I.denAt x • I.num x = (I.denAt x * 1) • I.num x := by rw [mul_one]
  have hgs : ∀ i x, (PP i).denAt x • (QQ i).num x =
      ((QQ i).denAt x * gs i x) • (PP i).num x :=
    finTwoCases (A := fun i => ∀ x, (PP i).denAt x • (QQ i).num x =
      ((QQ i).denAt x * gs i x) • (PP i).num x) hscale hIscale
  let P' := stagesFamily T D S δ σs PP
  let Q' := stagesFamily T D S δ σs QQ
  have hg (x) : (∏ i, gs i (unflatParameter D S x i)) = firstPairStageScalar ha hb hc g x := by
    rw [Fin.prod_univ_two]
    exact mul_one _
  refine ⟨P', Q', ?_, ?_, ?_, ?_⟩
  · exact isNormalizedPresentation_stagesFamily.{uF, uV} ψ ν D S δ σs hδ PP hPP
  · exact stagesFamily_isRegularAt.{uF, max uF uV} T D S δ σs QQ u hQQ
  · intro x
    with_reducible
      exact firstPairStage_scaledRelation.{uF, uV} (F := F) ha hb hc δ PP QQ gs g hgs hg x
  · let K : Blocks.{uF, max uF uV} T D := Parabolic.pairSmoothFamily T E Cw
    let C₀ := induced T (S 1) (δ 1) (id (u 1))
    have hC₀ : C₀ = induced T (oneBlock c hc) (fun _ => C) (fun _ => w) := rfl
    have eC : C₀.representation.Equiv Cw.representation := by
      rw [hC₀]
      exact Shahidi.oneBlockInductionEquiv T hc Cw.representation Cw.isSmooth
    let di : ∀ i, (innerBlocks T D S δ u i).representation.IntertwiningMap (K i).representation :=
      finTwoCases (A := fun i =>
        (innerBlocks T D S δ u i).representation.IntertwiningMap (K i).representation)
        d eC.toIntertwiningMap
    let A' := innerBlocks T D (blockDiagonalRefinement D S σs)
      (fun i => permutedBlocks (σs i) (δ i)) (fun i => permutedParameter (σs i) (u i))
    let ji : ∀ i, (K i).representation.IntertwiningMap (A' i).representation :=
      finTwoCases (A := fun i => (K i).representation.IntertwiningMap (A' i).representation)
        j ((I.value (u 1)).comp eC.symm.toIntertwiningMap)
    have h₀ : (QQ 0).value (u 0) = (ji 0).comp (di 0) := by
      change Q.value t = j.comp d
      exact hfactor
    have h₁ : (QQ 1).value (u 1) = (ji 1).comp (di 1) :=
      value_factors_through_equiv (I.value (u 1)) eC
    have hf : ∀ i, (QQ i).value (u i) = (ji i).comp (di i) :=
      finTwoCases (A := fun i => (QQ i).value (u i) = (ji i).comp (di i)) h₀ h₁
    with_reducible
      exact stagesFamily_value_factors.{uF, max uF uV} T D S δ σs QQ u K di ji hf

end FirstPair

end Langlands.NormalizedIntertwining
