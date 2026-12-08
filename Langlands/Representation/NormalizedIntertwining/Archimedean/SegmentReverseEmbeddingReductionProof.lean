import Langlands.Representation.NormalizedIntertwining.GenericSegmentRangeKeys
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentReverseEmbeddingInputs
import Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientSelf

/-!
# Reduction of the reverse segment embedding by Hermitian transposition

The proof applies the segment diagram to the reflected triples, recovers its surjection,
and applies Hermitian transposition. See the paired Markdown.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

private theorem exists_surjection_of_matching_images {F : Type} [RCLike F] {N : ℕ}
    {B C D E : BlockShape N} {π : Blocks F B} {τ : Blocks F C}
    {ρ : Blocks F D} {ρ' : Blocks F E} {s : Fin B.length → ℂ} {t : Fin C.length → ℂ}
    {u : Fin D.length → ℂ} {u' : Fin E.length → ℂ}
    (e : InducedMap τ t ρ u) (A : InducedMap π s ρ' u')
    (he : Function.Injective e.1)
    (hf : ∀ f, ∃ h, (e.1 h : GeneralLinear N F → ℂ) = A.1 f)
    (hb : ∀ h, ∃ f, (e.1 h : GeneralLinear N F → ℂ) = A.1 f) :
    ∃ p : InducedMap π s τ t, Function.Surjective p.1 := by
  have hmem f : (A.1 f : GeneralLinear N F → ℂ) ∈ inducedKFinite ρ u := by
    obtain ⟨h, hh⟩ := hf f
    exact hh ▸ (e.1 h).2
  obtain ⟨A', hA', hcoe⟩ := exists_retarget A.1 A.2 hmem
  have hA'r f : A' f ∈ LinearMap.range e.1 := by
    obtain ⟨h, hh⟩ := hf f
    exact ⟨h, Subtype.ext (hh.trans (hcoe f).symm)⟩
  let e' := LinearEquiv.ofInjective e.1 he
  let p := e'.symm.toLinearMap ∘ₗ A'.codRestrict (LinearMap.range e.1) hA'r
  have hep f : e.1 (p f) = A' f := by
    exact congrArg Subtype.val (e'.apply_symm_apply ⟨A' f, hA'r f⟩)
  have ⟨heK, heL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp e.2
  have ⟨hAK, hAL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp hA'
  refine ⟨⟨p, HarishChandraPair.mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩, ?_⟩
  · intro k f
    apply he
    rw [hep, heK, hep, hAK]
  · intro X f
    apply he
    rw [hep, heL, hep, hAL]
  · intro h
    obtain ⟨f, hf⟩ := hb h
    exact ⟨f, he ((hep f).trans (Subtype.ext ((hcoe f).trans hf.symm)))⟩

set_option maxHeartbeats 800000 in
private theorem segmentDiagram_surjection {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hD : DiscreteSeriesSegmentDiagramFor F S)
    {m : ℕ} (n k : Fin m → ℕ) (π : ∀ i, Block F (n i + 1))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t)
    (x : Fin m → ℝ) (J : Blocks F (segmentBlockShape n k))
    (hJ : ∀ i, IsSegmentQuotient (J i) (π i) (k i) (n i).succ_pos rfl (x i))
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (hx : ∀ i j : Fin m, i < j → -1 < x i + (k i : ℝ) / 2 - (x j + (k j : ℝ) / 2)) :
    let μ : Fin m → ℂ := fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)
    let B := segmentShape n k
    let lam' := permutedParameter (B := B) w'⁻¹ (segmentParameter k μ)
    Antitone (fun j => (lam' j).re) →
    ∃ p : InducedMap (B := permutedShape B w'⁻¹)
        (permutedBlocks (B := B) w'⁻¹ (segmentBlocks k π)) lam' J 0,
      Function.Surjective p.1 := by
  intro μ B lam' hanti
  have hcenter : (fun i : Fin m => (0 : Fin m → ℂ) i +
      ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) = μ := by
    funext i
    simp [μ]
  have hd := hD 1 m n k π hπ x J hJ 1 w' 0
  obtain ⟨E, -, he, -, -, -, -, hA, -, -, hN, hp⟩ := hd
    (by
      intro i j hij
      have h := hanti hij.le
      simp only [Pi.zero_apply, zero_add, Complex.sub_re]
      change -1 < (lam' i).re - (lam' j).re
      linarith)
    (by
      intro i a b hab
      simp only [Equiv.Perm.coe_one, id, Fin.lt_def, segmentPosition, finSigmaFinEquiv_apply]
      have : (a : ℕ) < b := hab
      omega)
    (by
      intro i j hij
      simpa only [Pi.zero_apply, zero_add, Complex.sub_re, Complex.ofReal_re] using hx i j hij)
  obtain ⟨A, hA, hAreg⟩ := hA
  obtain ⟨Q, hQ, hQreg⟩ := hN
  obtain ⟨hf, hb, -⟩ :=
    hp (A.value 0) (Q.value 0) ⟨A, hA, hAreg, rfl⟩ ⟨Q, hQ, hQreg, rfl⟩
  have hs : ∃ p : InducedMap _ _ J 0, Function.Surjective p.1 :=
    exists_surjection_of_matching_images (E 0) (A.value 0) (he 0) hf hb
  have hparam := congrArg (fun t => permutedParameter (B := B) w'⁻¹ (segmentParameter k t)) hcenter
  exact (congrArg (fun s => ∃ p : InducedMap (B := permutedShape B w'⁻¹)
    (permutedBlocks (B := B) w'⁻¹ (segmentBlocks k π)) s J 0, Function.Surjective p.1) hparam).mp hs

private theorem segmentParameter_reflected {m : ℕ} (k : Fin m → ℕ) (x : Fin m → ℝ)
    (j : Fin (∑ i, (k i + 1))) :
    segmentParameter k (fun i => ((-x i - (k i : ℝ) + (k i : ℝ) / 2 : ℝ) : ℂ))
        (segmentReversal k j) =
      -star (segmentParameter k (fun i => ((x i + (k i : ℝ) / 2 : ℝ) : ℂ)) j) := by
  unfold segmentParameter
  rw [segmentPosition_symm_segmentReversal]
  let z := (segmentPosition k).symm j
  have hz : ((Fin.rev z.2 : ℕ) : ℝ) + (z.2 : ℕ) = (k z.1 : ℝ) := by
    exact_mod_cast (show (Fin.rev z.2 : ℕ) + (z.2 : ℕ) = k z.1 by
      have h := z.2.isLt
      simp only [Fin.val_rev]
      omega)
  change (((k z.1 : ℝ) / 2 - ((Fin.rev z.2 : ℕ) : ℝ) : ℝ) : ℂ) +
      ((-x z.1 - (k z.1 : ℝ) + (k z.1 : ℝ) / 2 : ℝ) : ℂ) =
    -star ((((k z.1 : ℝ) / 2 - (z.2 : ℕ) : ℝ) : ℂ) +
      ((x z.1 + (k z.1 : ℝ) / 2 : ℝ) : ℂ))
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_neg, Complex.ofReal_inj]
  linarith

private theorem blocks_heq_of_pointwise {F : Type} [RCLike F] {N : ℕ}
    {B C : BlockShape N} (h : B = C) (hl : B.length = C.length)
    {π : Blocks F B} {τ : Blocks F C}
    (hπ : ∀ i, HEq (π i) (τ (Fin.cast hl i))) : HEq π τ := by
  subst C
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

private theorem surjection_transport {F : Type} [RCLike F] {N : ℕ}
    {B B' C : BlockShape N} {π : Blocks F B} {π' : Blocks F B'}
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} {τ : Blocks F C} {t : Fin C.length → ℂ}
    (hB : B = B') (hπ : HEq π π') (hs : HEq s s') :
    (∃ p : InducedMap π s τ t, Function.Surjective p.1) →
      ∃ p : InducedMap π' s' τ t, Function.Surjective p.1 := by
  subst B'
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hs
  exact id

set_option maxHeartbeats 900000 in
/-- A way to produce a reflected quotient from a given quotient suffices for the
existence input to the reverse embedding reduction. -/
theorem reverseEmbedding_of_inputs {F : Type} [RCLike F] [MeasurableSpace F]
    {S : ParameterSystem F} (hD : DiscreteSeriesSegmentDiagramFor F S)
    (hQ : ∀ (d : ℕ) (hd : 0 < d) (δ : Block F d),
      δ.IsIrreducibleAdmissible → (∃ t : ℝ, IsDiscreteSeriesBlock S δ t) →
      ∀ (k : ℕ) (a : ℝ) (J : Block F ((k + 1) * d)), IsSegmentQuotient J δ k hd rfl a →
        ∃ J' : Block F ((k + 1) * d), IsSegmentQuotient J' δ k hd rfl (-a - (k : ℝ)))
    (hDual : SegmentQuotientHermitianDualFor F S)
    (hTranspose : InducedHermitianTransposeFor F) :
    DiscreteSeriesSegmentReverseEmbeddingFor F S := by
  intro m n k π hπ x J hJ hx w' B π' lam' hanti
  let xDual : Fin m → ℝ := fun i => -x i - (k i : ℝ)
  choose quotient hJ' using fun i =>
    hQ (n i + 1) (n i).succ_pos (π i) (hπ i).1 (hπ i).2 (k i) (x i) (J i) (hJ i)
  let J' : Blocks F (segmentBlockShape n k) := quotient
  let wDual := segmentReversal k * w' * Fin.revPerm
  let Bdual := permutedShape B wDual⁻¹
  let Brev := permutedShape (permutedShape B w'⁻¹) Fin.revPerm
  let ρDual := permutedBlocks (B := B) wDual⁻¹ (segmentBlocks k π)
  let ρrev := permutedBlocks (B := permutedShape B w'⁻¹) Fin.revPerm π'
  let lamDual := permutedParameter (B := B) wDual⁻¹
    (segmentParameter k fun i => ((xDual i + (k i : ℝ) / 2 : ℝ) : ℂ))
  let lamRev := permutedParameter (B := permutedShape B w'⁻¹) Fin.revPerm lam'
  have hlam (j : Fin B.length) : lamDual j = -star (lamRev j) := by
    exact segmentParameter_reflected k x (w' (Fin.rev j))
  have hρ (j : Fin B.length) : HEq (ρDual j) (ρrev j) := by
    change HEq (π ((segmentPosition k).symm (segmentReversal k (w' (Fin.rev j)))).1)
      (π ((segmentPosition k).symm (w' (Fin.rev j))).1)
    rw [segmentPosition_symm_segmentReversal]
  have hB : Bdual = Brev := by
    refine BlockShape.ext_of_size rfl fun j => ?_
    change n ((segmentPosition k).symm (segmentReversal k (w' (Fin.rev j)))).1 + 1 =
      n ((segmentPosition k).symm (w' (Fin.rev j))).1 + 1
    rw [segmentPosition_symm_segmentReversal]
  have hDualAnti : Antitone (fun j => (lamDual j).re) := by
    intro i j hij
    have h := hanti (Fin.rev_le_rev.mpr hij)
    change (lamRev i).re ≤ (lamRev j).re at h
    simpa only [hlam, Complex.neg_re, Complex.star_def, Complex.conj_re, neg_le_neg_iff] using h
  have hxDual i j (hij : i < j) : -1 < xDual i + (k i : ℝ) / 2 - (xDual j + (k j : ℝ) / 2) := by
    dsimp only [xDual]
    linarith [hx i j hij]
  have hp := segmentDiagram_surjection hD n k π hπ xDual J' hJ' wDual hxDual hDualAnti
  have hzero : (fun j : Fin (segmentBlockShape n k).length =>
      -star ((0 : Fin (segmentBlockShape n k).length → ℂ) j)) = 0 := by
    ext j
    simp
  refine hTranspose _ Brev (segmentBlockShape n k) ρrev ρrev J J' ?_ ?_ lamRev 0 ?_
  · intro j
    let i := ((segmentPosition k).symm (w' (Fin.rev j))).1
    change (π i).IsIrreducibleAdmissible ∧ (π i).IsIrreducibleAdmissible ∧
      HasBlockHermitianPairing (π i) (π i)
    have hs := isSegmentQuotient_self_zero (π i) (hπ i).1 (n i).succ_pos (Nat.one_mul _)
    have hq : IsSegmentQuotient (π i) (π i) 0 (n i).succ_pos (Nat.one_mul _) 0 := by
      simpa using hs
    exact ⟨(hπ i).1, (hπ i).1,
      hDual (n i + 1) _ (π i) (hπ i).1 (hπ i).2 0 _ (Nat.one_mul _) 0 (π i) (π i) hq
        (by simpa using hq)⟩
  · intro i
    exact ⟨(hJ i).1, (hJ' i).1,
      hDual (n i + 1) _ (π i) (hπ i).1 (hπ i).2 (k i) _ rfl (x i)
        (J i) (J' i) (hJ i) (hJ' i)⟩
  · let P (t : Fin (segmentBlockShape n k).length → ℂ) : Prop :=
      ∃ p : InducedMap (B := Brev) ρrev (fun j => -star (lamRev j)) J' t, Function.Surjective p.1
    exact (congrArg P hzero.symm).mp
      (surjection_transport hB (blocks_heq_of_pointwise hB rfl hρ) (heq_of_eq (funext hlam)) hp)

/-- Hermitian transposition of the segment diagram for the reflected data gives the
reverse embedding over both archimedean fields. -/
theorem discreteSeriesSegmentReverseEmbedding_reduction :
    DiscreteSeriesSegmentReverseEmbeddingReductionStatement := by
  intro hD hQ hDual hTranspose
  exact ⟨reverseEmbedding_of_inputs hD.1
      (fun d hd δ hδ hdisc k a _ _ => hQ.1 d hd δ hδ hdisc k (-a - (k : ℝ))) hDual.1 hTranspose.1,
    reverseEmbedding_of_inputs hD.2
      (fun d hd δ hδ hdisc k a _ _ => hQ.2 d hd δ hδ hdisc k (-a - (k : ℝ))) hDual.2 hTranspose.2⟩

end Langlands.NormalizedIntertwining.Archimedean
