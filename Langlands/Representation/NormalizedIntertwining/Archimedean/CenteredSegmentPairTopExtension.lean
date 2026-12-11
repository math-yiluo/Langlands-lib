import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion
import Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopTail
import Langlands.Representation.NormalizedIntertwining.Archimedean.DecreasingDiscreteInductionReorder
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrependInducedSurjection
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientSelf

/-! # Restoring the highest entry in a pair of centered segments -/

open scoped BigOperators

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.Geometric
open private topFusionRank from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentTopFusion
open private segmentParameter_position from
  Langlands.Representation.NormalizedIntertwining.SegmentDiagramRegularLocus

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F]

private abbrev pairLengths (a b : ℕ) : Fin 2 → ℕ := ![a + 1, b]
private abbrev pairTailLengths (a b : ℕ) := segmentTopTailLengths (pairLengths a b)
private abbrev pairRank (n : Fin 2 → ℕ) (k : Fin 2 → ℕ) := ∑ i, (k i + 1) * (n i + 1)

private theorem pairTailRank (n : Fin 2 → ℕ) (a b : ℕ) :
    n 0 + 1 + pairRank n (pairTailLengths a b) = pairRank n (pairLengths a b) := by
  simp only [Fin.sum_univ_two]
  change n 0 + 1 + ((a + 1) * (n 0 + 1) + (b + 1) * (n 1 + 1)) =
    (a + 1 + 1) * (n 0 + 1) + (b + 1) * (n 1 + 1)
  rw [Nat.add_mul (a + 1) 1, Nat.one_mul]
  omega

private theorem pairTailRank_pos (n : Fin 2 → ℕ) (a b : ℕ) :
    0 < pairRank n (pairTailLengths a b) := by
  change 0 < ∑ i : Fin 2, (pairTailLengths a b i + 1) * (n i + 1)
  rw [Fin.sum_univ_two]
  exact Nat.add_pos_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) _

/-- The two centered quotients after deleting the highest entry of the first segment. -/
def centeredSegmentPairTailBlocks (n : Fin 2 → ℕ) (a b : ℕ)
    (Jtail : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (segmentBlockShape n (pairLengths a b))) :
    Blocks F (segmentBlockShape n (pairTailLengths a b)) :=
  Fin.cases (motive := fun i : Fin 2 => Block F ((segmentBlockShape n (pairTailLengths a b)).size i))
    Jtail (fun i => J i.succ)

private abbrev topExponent (a : ℕ) (x : Fin 2 → ℂ) : ℂ :=
  (↑(((a + 1 : ℕ) : ℝ) / 2) : ℂ) + x 0

private abbrev restoreTopOrder (a b : ℕ)
    (q : Equiv.Perm (Fin (∑ i, (pairTailLengths a b i + 1)))) :=
  (segmentTopTailIndex (pairLengths a b) (Nat.succ_pos a)).permCongr
    (Equiv.Perm.decomposeFin.symm (0, q))

private theorem prependTailFineData (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (x : Fin 2 → ℂ) (q : Equiv.Perm (Fin (∑ i, (pairTailLengths a b i + 1)))) :
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let C := permutedShape (segmentShape n k') q⁻¹
    let D := permutedShape (segmentShape n k) (restoreTopOrder a b q)⁻¹
    let τ := permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ)
    let t := permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' (segmentTopTailCenters x))
    let B := prependInducingShape (n 0 + 1) (Nat.succ_pos _) C (pairTailRank n a b)
    B = D ∧
      HEq (prependInducingBlocks (hd := Nat.succ_pos _) (hM := pairTailRank n a b) (δ 0) τ)
        (permutedBlocks (B := segmentShape n k) (restoreTopOrder a b q)⁻¹ (segmentBlocks k δ)) ∧
      HEq (Fin.cons (topExponent a x) t : Fin (C.length + 1) → ℂ)
        (permutedParameter (B := segmentShape n k) (restoreTopOrder a b q)⁻¹ (segmentParameter k x)) := by
  intro k k' C D τ t B
  let e := segmentTopTailIndex k (Nat.succ_pos a)
  let u := restoreTopOrder a b q
  let Γ := prependInducingBlocks (hd := Nat.succ_pos _) (hM := pairTailRank n a b) (δ 0) τ
  let v : Fin B.length → ℂ := Fin.cons (topExponent a x) t
  let Γ' := permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ)
  let v' := permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)
  have huv (j : Fin B.length) : u (e j) = e (Equiv.Perm.decomposeFin.symm (0, q) j) := by
    change (e.permCongr (Equiv.Perm.decomposeFin.symm (0, q))) (e j) = _
    rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  have hdata (i : Fin B.length) : B.size i = D.size (e i) ∧
      HEq (Γ i) (Γ' (e i)) ∧ v i = v' (e i) := by
    refine Fin.cases ?_ ?_ i
    · have htop : u (e 0) = segmentPosition k ⟨0, 0⟩ := by
        rw [huv, Equiv.Perm.decomposeFin_symm_apply_zero]
        exact segmentTopTailIndex_zero k (Nat.succ_pos a)
      have ho : ((segmentPosition k).symm (u (e 0))).1 = 0 := by
        rw [htop, Equiv.symm_apply_apply]
      change (_ = n ((segmentPosition k).symm (u (e 0))).1 + 1) ∧
        HEq (δ 0) (δ ((segmentPosition k).symm (u (e 0))).1) ∧
        topExponent a x = segmentParameter k x (u (e 0))
      refine ⟨congrArg (fun i => n i + 1) ho.symm, ?_, ?_⟩
      · rw [ho]
      · rw [htop, segmentParameter_position]
        simp [topExponent, k]
    · intro j
      have ht : u (e j.succ) = e (q j).succ := by
        rw [huv]
        simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
      change (_ = n ((segmentPosition k).symm (u (e j.succ))).1 + 1) ∧
        HEq (δ ((segmentPosition k').symm (q j)).1) (δ ((segmentPosition k).symm (u (e j.succ))).1) ∧
        segmentParameter k' (segmentTopTailCenters x) (q j) = segmentParameter k x (u (e j.succ))
      rw [ht]
      obtain ⟨ho, hp⟩ := segmentTopTail_data k x (Nat.succ_pos a) (q j)
      exact ⟨congrArg (fun i => n i + 1) ho.symm, by rw [ho], hp.symm⟩
  have h := inducingData_heq_of_labels (F := F) (π := Γ) (π' := Γ') (s := v) (s' := v')
    (Equiv.refl (Fin B.length)) e (fun _ => rfl)
    (fun i => (hdata i).1) (fun i => (hdata i).2.1) (fun i => (hdata i).2.2)
  exact ⟨eq_of_heq h.2.1, h.2.2⟩

private def fusionShapeAt {r : ℕ} (n a : ℕ)
    (h : ∑ i, (segmentTopFusionShape n a).size i = r) : BlockShape r where
  length := (segmentTopFusionShape n a).length
  size := (segmentTopFusionShape n a).size
  positive := (segmentTopFusionShape n a).positive
  sum_eq := h

private abbrev pairFullShape (n : Fin 2 → ℕ) (a b : ℕ) := segmentBlockShape n (pairLengths a b)

private def pairFusionRefinement (n : Fin 2 → ℕ) (a b : ℕ) : BlockRefinement (pairFullShape n a b) :=
  Fin.cases (motive := fun i : Fin 2 => BlockShape ((pairFullShape n a b).size i))
    (fusionShapeAt (n 0) a (topFusionRank (n 0) a).symm)
    (fun i => repeatedShape 0 ((pairFullShape n a b).size i.succ)
      ((pairFullShape n a b).positive i.succ) (Nat.one_mul _))

private def pairFusionBlocks (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jtail : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) :
    ∀ i, Blocks F (pairFusionRefinement n a b i) :=
  Fin.cases (motive := fun i : Fin 2 => Blocks F (pairFusionRefinement n a b i))
    (segmentTopFusionBlocks δ Jtail) (fun i _ => J i.succ)

private def pairFusionOffsets (n : Fin 2 → ℕ) (a b : ℕ) :
    ∀ i, Fin (pairFusionRefinement n a b i).length → ℂ :=
  Fin.cases (motive := fun i : Fin 2 => Fin (pairFusionRefinement n a b i).length → ℂ)
    (segmentTopFusionParameter a) (fun _ _ => 0)

private theorem pairFusionFlattenedData (n : Fin 2 → ℕ) (a b : ℕ) (δ : Block F (n 0 + 1))
    (Jtail : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ) :
    let B := pairFullShape n a b
    let R := pairFusionRefinement n a b
    let C := segmentBlockShape n (pairTailLengths a b)
    B.flatten R = prependInducingShape (n 0 + 1) (Nat.succ_pos _) C (pairTailRank n a b) ∧
      HEq (flattenedBlocks (B := B) (S := R) (pairFusionBlocks n a b δ Jtail J))
        (prependInducingBlocks (hd := Nat.succ_pos _) (hM := pairTailRank n a b) δ
          (centeredSegmentPairTailBlocks n a b Jtail J)) ∧
      HEq (complexRefinedParameter B R (pairFusionOffsets n a b) x)
        (Fin.cons (topExponent a x) (segmentTopTailCenters x) : Fin 3 → ℂ) := by
  intro B R C
  let e := B.flattenBlockEquiv R
  have hl : (B.flatten R).length = 3 := by
    change (∑ i : Fin 2, (R i).length) = 3
    rw [Fin.sum_univ_two]
    rfl
  let e' := e.trans (finCongr hl)
  let D := prependInducingShape (n 0 + 1) (Nat.succ_pos _) C (pairTailRank n a b)
  let Γ := pairFusionBlocks n a b δ Jtail J
  let Γ' := prependInducingBlocks (hd := Nat.succ_pos _) (hM := pairTailRank n a b) δ
    (centeredSegmentPairTailBlocks n a b Jtail J)
  let v : Fin D.length → ℂ := Fin.cons (topExponent a x) (segmentTopTailCenters x)
  have he₀ : e' ⟨(0 : Fin 2), (0 : Fin 2)⟩ = 0 := by
    apply Fin.ext
    rfl
  have he₁ : e' ⟨(0 : Fin 2), (1 : Fin 2)⟩ = 1 := by
    apply Fin.ext
    rfl
  have he₂ : e' ⟨(1 : Fin 2), (0 : Fin 1)⟩ = 2 := by
    apply Fin.ext
    rfl
  have hdata (q : Σ i : Fin 2, Fin (R i).length) :
      (R q.1).size q.2 = D.size (e' q) ∧ HEq (Γ q.1 q.2) (Γ' (e' q)) ∧
        x q.1 + pairFusionOffsets n a b q.1 q.2 = v (e' q) := by
    obtain ⟨i, j⟩ := q
    fin_cases i
    · change Fin 2 at j
      fin_cases j
      · erw [he₀]
        refine ⟨Nat.one_mul _, cast_heq _ _, ?_⟩
        exact add_comm _ _
      · erw [he₁]
        exact ⟨rfl, HEq.rfl, (sub_eq_add_neg _ _).symm⟩
    · change Fin 1 at j
      fin_cases j
      erw [he₂]
      exact ⟨rfl, HEq.rfl, add_zero _⟩
  have h := inducingData_heq_of_labels (F := F)
    (π := flattenedBlocks (B := B) (S := R) Γ) (π' := Γ')
    (s := complexRefinedParameter B R (pairFusionOffsets n a b) x) (s' := v)
    e e' (fun _ => rfl) ?_ ?_ ?_
  · exact ⟨eq_of_heq h.2.1, h.2.2⟩
  · intro q
    rw [B.flatten_size_flattenBlockEquiv]
    exact (hdata q).1
  · intro q
    change HEq (Γ (e.symm (e q)).1 (e.symm (e q)).2) (Γ' (e' q))
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.1
  · intro q
    change x (e.symm (e q)).1 + pairFusionOffsets n a b (e.symm (e q)).1 (e.symm (e q)).2 = v (e' q)
    rw [Equiv.symm_apply_apply]
    exact (hdata q).2.2

section

variable [MeasurableSpace F] {S : ParameterSystem F}

private theorem segmentTopFusionAtRank (hTop : CenteredSegmentTopFusionFor F S)
    (n a : ℕ) {r : ℕ} (h : (a + 1 + 1) * (n + 1) = r)
    (δ : Block F (n + 1)) (Jtail : Block F ((a + 1) * (n + 1))) (J : Block F r)
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S δ x)
    (htail : IsSegmentQuotient Jtail δ a n.succ_pos rfl (-(a : ℝ) / 2))
    (hJ : IsSegmentQuotient J δ (a + 1) n.succ_pos h (-((a + 1 : ℕ) : ℝ) / 2)) :
    let B := fusionShapeAt n a ((topFusionRank n a).symm.trans h)
    let Γ : Blocks F B := segmentTopFusionBlocks δ Jtail
    let v := segmentTopFusionParameter a
    ∃ Q : HarishChandraPair.coefficientIntertwiners (inducedRep Γ v) (inducedLie Γ v) J.gkRep J.gkLie,
      Function.Surjective Q.1 := by
  have hr := (topFusionRank n a).symm.trans h
  cases hr
  exact hTop n a δ Jtail J hδ htail hJ

end

private theorem admissible_castBlock {r s : ℕ} (h : r = s) {δ : Block F r}
    (hδ : IsAdmissibleGKModule δ.gkRep) :
    IsAdmissibleGKModule (cast (congrArg (Block F) h) δ).gkRep := by
  subst s
  exact hδ

private theorem singletonZeroQuotient {d : ℕ} (J : Block F d) (hd : 0 < d)
    (hJ : J.IsIrreducibleAdmissible) :
    let B := repeatedShape 0 d hd (Nat.one_mul d)
    let Γ : Blocks F B := fun _ => J
    let v : Fin 1 → ℂ := 0
    ∃ Q : HarishChandraPair.coefficientIntertwiners (inducedRep Γ v) (inducedLie Γ v) J.gkRep J.gkLie,
      Function.Surjective Q.1 := by
  have h := (isSegmentQuotient_self_zero J hJ hd (Nat.one_mul d)).2
  have hv : (fun j : Fin 1 => (↑((-((0 : ℕ) : ℝ) / 2) + ((0 : ℕ) : ℝ) - (j : ℕ)) : ℂ)) = 0 := by
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num
  erw [hv] at h
  obtain ⟨Q, hQ, hsQ⟩ := h
  exact ⟨⟨Q, hQ⟩, hsQ⟩

/-- A quotient for the shortened pair extends to a quotient for the full pair
when the first segment has a maximal upper endpoint. -/
def CenteredSegmentPairTopExtensionFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (n : Fin 2 → ℕ) (a b : ℕ) (δ : ∀ i, Block F (n i + 1))
    (Jtail : Block F ((a + 1) * (n 0 + 1))) (J : Blocks F (pairFullShape n a b)) (x : Fin 2 → ℂ),
    (∀ i, (δ i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (δ i) t) →
    IsSegmentQuotient Jtail (δ 0) a (n 0).succ_pos rfl (-(a : ℝ) / 2) →
    (∀ i, IsSegmentQuotient (J i) (δ i) (pairLengths a b i) (n i).succ_pos rfl
      (-((pairLengths a b i : ℕ) : ℝ) / 2)) →
    (x 1).re + (b : ℝ) / 2 ≤ (x 0).re + ((a + 1 : ℕ) : ℝ) / 2 →
    let k := pairLengths a b
    let k' := pairTailLengths a b
    let x' := segmentTopTailCenters x
    ∀ (q : Equiv.Perm (Fin (∑ i, (k' i + 1)))),
      Antitone (fun j => (segmentParameter k' x' (q j)).re) →
      (∃ Q : InducedMap (permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ))
          (permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x'))
          (centeredSegmentPairTailBlocks n a b Jtail J) x', Function.Surjective Q.1) →
      ∀ (u : Equiv.Perm (Fin (∑ i, (k i + 1)))),
        Antitone (fun j => (segmentParameter k x (u j)).re) →
        ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) u⁻¹ (segmentBlocks k δ))
            (permutedParameter (B := segmentShape n k) u⁻¹ (segmentParameter k x)) J x,
          Function.Surjective Q.1

set_option maxHeartbeats 5000000 in
private theorem centeredSegmentPairTopExtensionFor [MeasurableSpace F] {S : ParameterSystem F}
    (hTop : CenteredSegmentTopFusionFor F S) (hPre : PrependInducedSurjectionFor F)
    (hRefine : RefinementToBlockSurjectionsFor F) (hReorder : DecreasingDiscreteInductionReorderFor F S) :
    CenteredSegmentPairTopExtensionFor F S := by
  intro n a b δ Jtail J x hδ htail hJ hmax k k' x' q hq hQ u hu
  let C := segmentBlockShape n k'
  let τ := centeredSegmentPairTailBlocks n a b Jtail J
  let B := pairFullShape n a b
  let R := pairFusionRefinement n a b
  let Γ := pairFusionBlocks n a b (δ 0) Jtail J
  let v := pairFusionOffsets n a b
  let z := topExponent a x
  let w := restoreTopOrder a b q
  have hτ (i : Fin 2) : IsAdmissibleGKModule (τ i).gkRep := by
    fin_cases i
    · exact htail.1.2
    · exact (hJ (1 : Fin 2)).1.2
  have hΓ (i : Fin 2) : ∀ j, IsAdmissibleGKModule ((Γ i) j).gkRep := by
    fin_cases i
    · intro j
      change Fin 2 at j
      fin_cases j
      · exact admissible_castBlock (Nat.one_mul (n 0 + 1)).symm (hδ 0).1.2
      · exact htail.1.2
    · exact fun _ => (hJ (1 : Fin 2)).1.2
  have hInner (i : Fin 2) :
      ∃ T : HarishChandraPair.coefficientIntertwiners (inducedRep (Γ i) (v i))
        (inducedLie (Γ i) (v i)) (J i).gkRep (J i).gkLie, Function.Surjective T.1 := by
    fin_cases i
    · exact segmentTopFusionAtRank hTop (n 0) a rfl (δ 0) Jtail (J (0 : Fin 2))
        (hδ 0) htail (hJ (0 : Fin 2))
    · exact singletonZeroQuotient (J (1 : Fin 2)) (B.positive (1 : Fin 2)) (hJ (1 : Fin 2)).1
  obtain ⟨hShape, hCoeffs, hParams⟩ := pairFusionFlattenedData n a b (δ 0) Jtail J x
  have hCoarse : ∃ T : InducedMap
      (B := prependInducingShape (n 0 + 1) (Nat.succ_pos _) C (pairTailRank n a b))
      (prependInducingBlocks (δ 0) τ) (Fin.cons z x') J x, Function.Surjective T.1 := by
    have h := hRefine (pairRank n k) B R Γ v J x hΓ hInner
    exact inducedSurjection_congr (F := F) (π := flattenedBlocks (B := B) (S := R) Γ)
      (s := complexRefinedParameter B R v x) (τ := J) (t := x)
      hShape hCoeffs hParams rfl HEq.rfl HEq.rfl h
  let D := permutedShape (segmentShape n k') q⁻¹
  let Δ := permutedBlocks (B := segmentShape n k') q⁻¹ (segmentBlocks k' δ)
  let s := permutedParameter (B := segmentShape n k') q⁻¹ (segmentParameter k' x')
  have hΔ (i : Fin D.length) : IsAdmissibleGKModule (Δ i).gkRep :=
    (hδ ((segmentPosition k').symm (q i)).1).1.2
  obtain ⟨V, hV⟩ := hPre (pairRank n k') (pairRank n k) (n 0 + 1) (pairTailRank_pos n a b)
    (Nat.succ_pos _) (pairTailRank n a b) D C (δ 0) z Δ τ s x' (hδ 0).1.2 hΔ hτ hQ
  obtain ⟨T, hT⟩ := hCoarse
  obtain ⟨hShape', hCoeffs', hParams'⟩ := prependTailFineData n a b δ x q
  have hFull : ∃ Q : InducedMap (permutedBlocks (B := segmentShape n k) w⁻¹ (segmentBlocks k δ))
      (permutedParameter (B := segmentShape n k) w⁻¹ (segmentParameter k x)) J x,
      Function.Surjective Q.1 := by
    exact inducedSurjection_congr (F := F) (π := prependInducingBlocks (δ 0) Δ)
      (s := (Fin.cons z s : Fin (D.length + 1) → ℂ)) (τ := J) (t := x)
      hShape' hCoeffs' hParams' rfl HEq.rfl HEq.rfl
      ⟨HarishChandraPair.coefficientIntertwinersComp V T, hT.comp hV⟩
  obtain ⟨Q, hQ'⟩ := hFull
  have hw : Antitone (fun j => (segmentParameter k x (w j)).re) := by
    refine segmentTopTailOrder_antitone k x (Nat.succ_pos a) ?_ q hq
    intro i
    fin_cases i
    · exact le_rfl
    · exact hmax
  obtain ⟨U, hU⟩ := hReorder (pairRank n k) (segmentShape n k) (segmentBlocks k δ)
    (segmentParameter k x) u w (fun i => hδ ((segmentPosition k).symm i).1) hu hw
  exact ⟨HarishChandraPair.coefficientIntertwinersComp U Q, hQ'.comp hU.surjective⟩

/-- Restoring the highest entry preserves the existence of the decreasing
fine quotient over both archimedean fields. -/
def CenteredSegmentPairTopExtensionStatement : Prop :=
  CenteredSegmentPairTopExtensionFor ℝ realParameterSystem ∧
    CenteredSegmentPairTopExtensionFor ℂ complexParameterSystem

theorem centeredSegmentPairTopExtension : CenteredSegmentPairTopExtensionStatement :=
  ⟨centeredSegmentPairTopExtensionFor centeredSegmentTopFusion.1 prependInducedSurjection.1
    refinementSurjections.1.1 decreasingDiscreteInductionReorder.1,
  centeredSegmentPairTopExtensionFor centeredSegmentTopFusion.2 prependInducedSurjection.2
    refinementSurjections.2.1 decreasingDiscreteInductionReorder.2⟩

end Langlands.NormalizedIntertwining.Archimedean
