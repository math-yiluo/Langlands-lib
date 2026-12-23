import Langlands.Endoscopy.CoTempered.MixedBlockCenter
import Langlands.Endoscopy.Parameter.ArthurBlocksProof
import Langlands.Representation.Classification.SpehPairEqualCenter

/-! # Tadić rectangles in the labels of a mixed Arthur row and of its swap -/

noncomputable section

namespace Langlands.Classification

open PadicField.TopologicalData

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}

/-- Tadić's rectangle `a(n,d)^ρ` on a unitary cuspidal datum `ρ`, with `n` segments
of length `d`. -/
structure TadicRectangle (T : F.TopologicalData) where
  base : T.CuspidalDatum.{uV, uF}
  unitary : base.IsUnitary
  count : ℕ+
  length : ℕ+

namespace TadicRectangle

/-- The multisegment `a(n,d)^ρ`. -/
def multisegment (R : TadicRectangle.{uF, uV} T) : T.Multisegment.{uV, uF} :=
  tadicMultisegment R.base R.count R.length R.length.pos

/-- The transposed rectangle `a(d,n)^ρ`. -/
def transpose (R : TadicRectangle.{uF, uV} T) : TadicRectangle.{uF, uV} T :=
  ⟨R.base, R.unitary, R.length, R.count⟩

end TadicRectangle

/-- `M` is a sum of rectangles `a(n_i,d_i)^(ρ_i)` on unitary cuspidal data and `M'` is the
sum of the transposed rectangles `a(d_i,n_i)^(ρ_i)`. -/
def IsTadicTransposePair (M M' : T.Multisegment.{uV, uF}) : Prop :=
  ∃ L : Multiset (TadicRectangle.{uF, uV} T),
    M = (L.map TadicRectangle.multisegment).sum ∧
      M' = (L.map fun R => R.transpose.multisegment).sum

namespace IsTadicTransposePair

theorem single (R : TadicRectangle.{uF, uV} T) :
    IsTadicTransposePair R.multisegment R.transpose.multisegment :=
  ⟨{R}, by simp, by simp⟩

theorem zero : IsTadicTransposePair (0 : T.Multisegment.{uV, uF}) 0 :=
  ⟨0, by simp, by simp⟩

theorem add {M M' N N' : T.Multisegment.{uV, uF}} (h : IsTadicTransposePair M M')
    (h' : IsTadicTransposePair N N') : IsTadicTransposePair (M + N) (M' + N') := by
  obtain ⟨L, rfl, rfl⟩ := h
  obtain ⟨L', rfl, rfl⟩ := h'
  exact ⟨L + L', by simp, by simp⟩

theorem sum {ι : Type*} [Fintype ι] {M M' : ι → T.Multisegment.{uV, uF}}
    (h : ∀ i, IsTadicTransposePair (M i) (M' i)) :
    IsTadicTransposePair (∑ i, M i) (∑ i, M' i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a).add ih

/-- The pair written with finitely many indexed rectangles. -/
theorem exists_fin {M M' : T.Multisegment.{uV, uF}} (h : IsTadicTransposePair M M') :
    ∃ (r : ℕ) (ρ : Fin r → T.CuspidalDatum.{uV, uF}) (A B : Fin r → ℕ)
      (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i), (∀ i, (ρ i).IsUnitary) ∧
      M = ∑ i, tadicMultisegment (ρ i) (B i) (A i) (hA i) ∧
      M' = ∑ i, tadicMultisegment (ρ i) (A i) (B i) (hB i) := by
  obtain ⟨L, rfl, rfl⟩ := h
  let l := L.toList
  refine ⟨l.length, fun i => l[i.1].base, fun i => l[i.1].length, fun i => l[i.1].count,
    fun i => l[i.1].length.pos, fun i => l[i.1].count.pos, fun i => l[i.1].unitary, ?_, ?_⟩
  · have h := Fin.sum_univ_fun_getElem l TadicRectangle.multisegment
    have e1 : (L.map TadicRectangle.multisegment).sum =
        (l.map TadicRectangle.multisegment).sum := by
      conv_lhs => rw [← Multiset.coe_toList L]
      rw [Multiset.map_coe, Multiset.sum_coe]
    rw [e1, ← h]
    rfl
  · have h := Fin.sum_univ_fun_getElem l fun R => R.transpose.multisegment
    have e1 : (L.map fun R => R.transpose.multisegment).sum =
        (l.map fun R => R.transpose.multisegment).sum := by
      conv_lhs => rw [← Multiset.coe_toList L]
      rw [Multiset.map_coe, Multiset.sum_coe]
    rw [e1, ← h]
    rfl

end IsTadicTransposePair

theorem tadicMultisegment_one (ρ : T.CuspidalDatum.{uV, uF}) (d : ℕ) (hd : 0 < d) :
    tadicMultisegment ρ 1 d hd = {tadicCenteredSegment ρ d hd 0} := by
  simp [tadicMultisegment]

/-- The `n` twists `ν^j Γ`, `0 ≤ j < n`, of a suitably placed segment form `a(n,d)^ρ`. -/
theorem sum_twist_eq_tadicMultisegment (ρ : T.CuspidalDatum.{uV, uF}) (n d : ℕ) (hd : 0 < d)
    (Γ : T.Segment.{uV, uF}) (x : ℝ) (hl : Γ.length = d)
    (hb : Γ.base = ρ.twist (-(((n : ℝ) - 1) / 2) - ((d : ℝ) - 1) / 2 - x)) :
    ∑ j : Fin n, ({Γ.twist ((j : ℕ) + x)} : T.Multisegment.{uV, uF}) =
      tadicMultisegment ρ n d hd := by
  rw [Fin.sum_univ_eq_sum_range (fun j => ({Γ.twist ((j : ℝ) + x)} : T.Multisegment.{uV, uF})),
    Finset.sum_eq_multiset_sum, Finset.range_val, tadicMultisegment]
  have hf : (fun j : ℕ => ({Γ.twist ((j : ℝ) + x)} : T.Multisegment.{uV, uF})) =
      (fun Δ => ({Δ} : T.Multisegment.{uV, uF})) ∘
        fun j : ℕ => tadicCenteredSegment ρ d hd ((j : ℝ) - ((n : ℝ) - 1) / 2) := by
    funext j
    obtain ⟨β, m, hm⟩ := Γ
    subst hl
    simp only [Function.comp_apply, Segment.twist, tadicCenteredSegment] at hb ⊢
    subst hb
    rw [CuspidalDatum.twist_twist]
    congr 3
    ring
  rw [hf, ← Multiset.map_map, Multiset.sum_map_singleton]

namespace SpehPair

/-- A segment with center `0` is the centered Tadić segment of its length on a unitary
cuspidal datum. -/
theorem exists_unitary_of_hasCenter_zero {Γ : T.Segment.{max uF uV, uF}}
    (hc : SegmentCenter.HasCenter Γ 0) :
    ∃ ρ : T.CuspidalDatum.{max uF uV, uF}, ρ.IsUnitary ∧
      Γ = tadicCenteredSegment ρ Γ.length Γ.length_pos 0 := by
  obtain ⟨ρ, hρ, h⟩ := exists_unitary_of_hasCenter hc
  rw [neg_zero, Segment.twist_zero] at h
  exact ⟨ρ, hρ, h⟩

end SpehPair

end Langlands.Classification

namespace Langlands.Endoscopy.CoTempered.MixedOperators
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.LocalKind
open Langlands.Endoscopy.Classification Langlands.Classification
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure
open Langlands.Correspondence PadicField.TopologicalData SegmentCenter
universe u t l
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

namespace BlockLift

/-- The character of `Sym^(d-1)` at `diag(s, s⁻¹)`. -/
theorem symmetricTrace_diag2 (d : ℕ+) {s : ℂ} (hs : s ≠ 0) :
    symmetricTrace d (Matrix.SpecialLinearGroup.diag2 s hs) =
      ∑ j : Fin d, s ^ (((d : ℕ) : ℤ) - 1 - 2 * (j : ℕ)) := by
  simp only [symmetricTrace, Matrix.trace, Matrix.diag_apply, GlobalGL.arthurHom_apply,
    ArthurBlocks.arthurEntry_diag2, ↓reduceIte]

theorem symmetricTrace_one (b : SL₂) : symmetricTrace 1 b = 1 := by
  simp only [symmetricTrace, Matrix.trace, Matrix.diag_apply]
  change ∑ i : Fin 1, GlobalGL.arthurEntry 1 b i i = 1
  simp [GlobalGL.arthurEntry]

theorem symmetricTrace_two_inv (b : SL₂) :
    symmetricTrace 2 b⁻¹ = Matrix.trace (b : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp only [symmetricTrace, Matrix.trace, Matrix.diag_apply]
  change ∑ i : Fin 2, GlobalGL.arthurEntry 2 b⁻¹ i i = _
  simp [Fin.sum_univ_two, GlobalGL.arthurEntry, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  ring

end BlockLift

private theorem half_ne_zero (w : weilSubgroup F E) : ((artinNorm F E).half w : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((artinNorm F E).positive w)).ne'

private theorem diagonal_inv (w : weilSubgroup F E) :
    ((artinNorm F E).diagonal w)⁻¹ =
      Matrix.SpecialLinearGroup.diag2 (((artinNorm F E).half w : ℂ)⁻¹)
        (inv_ne_zero (half_ne_zero w)) := by
  have h : ((artinNorm F E).diagonal w).val =
      !![((artinNorm F E).half w : ℂ), 0; 0, ((artinNorm F E).half w : ℂ)⁻¹] :=
    Matrix.SpecialLinearGroup.diag2_coe' (half_ne_zero w)
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_inv, h, Matrix.SpecialLinearGroup.diag2_coe',
    Matrix.adjugate_fin_two_of, inv_inv]
  simp

/-- `h^m h^(2j-m) = |w|^j` for `h = |w|^(1/2)`. -/
private theorem half_power (w : weilSubgroup F E) (m j : ℕ) :
    ((artinNorm F E).half w : ℂ) ^ m *
        ((artinNorm F E).half w : ℂ)⁻¹ ^ (((m + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) =
      (artinPower F E (j : ℝ) w : ℂ) := by
  have hs := half_ne_zero (F := F) (E := E) w
  have hN := ((artinNorm F E).positive w).le
  rw [inv_zpow', ← zpow_natCast, ← zpow_add₀ hs,
    show (m : ℤ) + -(((m + 1 : ℕ) : ℤ) - 1 - 2 * (j : ℤ)) = ((2 * j : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul]
  change (((Real.sqrt ((artinNorm F E).norm w) : ℝ) : ℂ) ^ 2) ^ j =
    (((artinNorm F E).norm w ^ (j : ℝ) : ℝ) : ℂ)
  rw [← Complex.ofReal_pow, Real.sq_sqrt hN, Real.rpow_natCast, Complex.ofReal_pow]

namespace ArtinBlock

/-- The block `σ ⊗ Sp(m+1)` on the Weil representation of a given block. -/
def withSpecial (X : ArtinBlock.{u,t} F E) (m : ℕ) : ArtinBlock.{u,t} F E :=
  ⟨X.weil, X.regular, m⟩

variable (X : ArtinBlock.{u,t} F E)

theorem trace_withSpecial_zero (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((X.withSpecial 0).rep.val (w,b)).val = X.weilTrace w := by
  rw [(X.withSpecial 0).trace]
  change X.weilTrace w * (_ ^ 0 * BlockLift.symmetricTrace 1 b⁻¹) = _
  rw [BlockLift.symmetricTrace_one, pow_zero, mul_one, mul_one]

theorem trace_withSpecial_one (w : weilSubgroup F E) (b : SL₂) :
    Matrix.trace ((X.withSpecial 1).rep.val (w,b)).val =
      X.weilTrace w * (((artinNorm F E).half w : ℂ) *
        Matrix.trace (b : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [(X.withSpecial 1).trace]
  change X.weilTrace w * (_ ^ 1 * BlockLift.symmetricTrace 2 b⁻¹) = _
  rw [BlockLift.symmetricTrace_two_inv, pow_one]

/-- On the Artin diagonal the block has the trace of the uncentered string
`σ ⊕ σν ⊕ … ⊕ σν^m`. -/
theorem trace_diagonal (w : weilSubgroup F E) :
    Matrix.trace (X.rep.val (w, (artinNorm F E).diagonal w)).val =
      X.weilTrace w * ∑ j : Fin (X.m + 1), (artinPower F E ((j : ℕ) : ℝ) w : ℂ) := by
  rw [X.trace, diagonal_inv, BlockLift.symmetricTrace_diag2, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => half_power w X.m j

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

theorem seg_withSpecial_base (m : ℕ) : ((X.withSpecial m).seg c₀).base = (X.seg c₀).base := rfl

theorem seg_length : (X.seg c₀).length = X.m + 1 := rfl

end ArtinBlock

variable (c₀ : SupercuspidalMap.{u,t,max u l} (E.asPadicField (p := p)))

/-- Additivity of labels over an arbitrary finite index type. -/
theorem artinLabel_sum_fintype {ι : Type*} [Fintype ι] {n : ℕ} {d : ι → ℕ}
    (φ : LRep nonarchimedean (weilSubgroup F E) n)
    (X : ∀ i, LRep nonarchimedean (weilSubgroup F E) (d i)) (hd : ∀ i, 0 < d i)
    (ht : ∀ w b, Matrix.trace (φ.val (w,b)).val = ∑ i, Matrix.trace ((X i).val (w,b)).val) :
    artinLabel c₀ φ = ∑ i, artinLabel c₀ (X i) := by
  let e := Fintype.equivFin ι
  have h := artinLabel_sum c₀ φ (d := fun j => d (e.symm j)) (fun j => X (e.symm j))
    (fun j => hd _) (fun w b => by
      rw [ht]
      exact (Equiv.sum_comp e.symm (fun i => Matrix.trace ((X i).val (w,b)).val)).symm)
  rw [h]
  exact Equiv.sum_comp e.symm (fun i => artinLabel c₀ (X i))

/-- Label of a twist of a block with its single segment. -/
theorem artinLabel_twist_block (h₀ : IsSupercuspidalCorrespondence _ c₀) (X : ArtinBlock.{u,t} F E)
    (s : ℝ) : artinLabel c₀ (twistL (artinPower F E s) X.rep) = {(X.seg c₀).twist s} := by
  rw [artinLabel_twist c₀ h₀ X.pos, X.label]
  rfl

/-- The labels of a tempered A-parameter and of its swap form a transposed pair: a
tempered block `σ ⊗ Sp(a)` gives `a(1,a)^ρ` and the swapped block `σ ⊗ S_a` gives
`a(a,1)^ρ`. -/
theorem rowLabel_tempered (h₀ : IsSupercuspidalCorrespondence _ c₀) {a : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) a) (ha : 0 < a) (hA : TemperedA A) :
    IsTadicTransposePair (rowLabel c₀ A) (rowLabel c₀ (swapRep A)) := by
  obtain ⟨B⟩ := BlockDecomposition.exists_decomposition.{u,t} (associatedArtinRep A) ha
  have ht : TemperedL (associatedArtinRep A) := by
    have he : lWeil (associatedArtinRep A).val = aWeil A.val :=
      funext fun w => (tempered_eval hA w 1 1).symm
    unfold TemperedL
    rw [he]
    exact A.property.2
  have hs : rowLabel c₀ A = ∑ i, {(B.X i).seg c₀} := by
    rw [rowLabel, artinLabel_sum c₀ _ (fun i => (B.X i).rep) (fun i => (B.X i).pos) B.trace]
    exact Finset.sum_congr rfl fun i _ => (B.X i).label c₀
  have hT : rowLabel c₀ (swapRep A) =
      ∑ i, ∑ j : Fin ((B.X i).m + 1), {(((B.X i).withSpecial 0).seg c₀).twist ((j : ℕ) + 0)} := by
    rw [rowLabel, artinLabel_sum_fintype c₀ _ (ι := Σ i, Fin ((B.X i).m + 1))
      (fun x => twistL (artinPower F E ((x.2 : ℕ) + 0)) ((B.X x.1).withSpecial 0).rep)
      (fun x => ((B.X x.1).withSpecial 0).pos), Fintype.sum_sigma]
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        artinLabel_twist_block c₀ h₀ _ _
    · intro w b
      change Matrix.trace (A.val ((w, (artinNorm F E).diagonal w), b)).val = _
      rw [tempered_eval hA, B.trace, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(B.X i).trace_diagonal, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_twistL_artinPower, ArtinBlock.trace_withSpecial_zero, add_zero, mul_comm]
  rw [hs, hT]
  refine IsTadicTransposePair.sum fun i => ?_
  have hc : HasCenter ((B.X i).seg c₀) 0 := (B.X i).center c₀ h₀ (B.det_norm ht i)
  obtain ⟨ρ, hρ, hΓ⟩ := SpehPair.exists_unitary_of_hasCenter_zero hc
  let R : TadicRectangle.{u, max u l} (fieldData F E) :=
    ⟨ρ, hρ, 1, (B.X i).m.succPNat⟩
  have h1 : {(B.X i).seg c₀} = R.multisegment := by
    rw [hΓ]
    exact (tadicMultisegment_one ρ _ _).symm
  have h2 : ∑ j : Fin ((B.X i).m + 1), {(((B.X i).withSpecial 0).seg c₀).twist ((j : ℕ) + 0)} =
      R.transpose.multisegment := by
    change _ = tadicMultisegment ρ ((B.X i).m + 1) 1 _
    refine sum_twist_eq_tadicMultisegment ρ _ 1 _ _ 0 rfl ?_
    rw [ArtinBlock.seg_withSpecial_base, hΓ]
    change ρ.twist (0 - (((((B.X i).m + 1 : ℕ) : ℝ) - 1) / 2)) = _
    congr 1
    push_cast
    ring
  rw [h1, h2]
  exact IsTadicTransposePair.single R

/-- The labels of the shape block `φ₀ ⊠ S₂` and of its swap form a transposed pair:
`a(2,a)^ρ` and `a(a,2)^ρ` for the special block `σ ⊗ Sp(a)` of `φ₀`. -/
theorem rowLabel_shape (h₀ : IsSupercuspidalCorrespondence _ c₀) {a : ℕ}
    {A : ARep nonarchimedean (weilSubgroup F E) a} (s : Shape A) :
    IsTadicTransposePair (rowLabel c₀ A) (rowLabel c₀ (swapRep A)) := by
  obtain ⟨X, hX⟩ := s.baseBlock
  have hb : rowLabel c₀ s.base = {X.seg c₀} := by
    rw [rowLabel, artinLabel_congr c₀ _ X.rep X.pos (fun w b => hX _ _ _), X.label]
  have hc : HasCenter (X.seg c₀) 0 :=
    rowLabel_center c₀ h₀ s.base s.pos s.tempered _ (by rw [hb]; exact Multiset.mem_singleton_self _)
  obtain ⟨ρ, hρ, hΓ⟩ := SpehPair.exists_unitary_of_hasCenter_zero hc
  have hsrc : rowLabel c₀ A = spehSegmentMultisegment (X.seg c₀) 2 := s.rowLabel_source c₀ h₀ hb
  have htgt : rowLabel c₀ (swapRep A) =
      ∑ j : Fin (X.m + 1), {((X.withSpecial 1).seg c₀).twist ((j : ℕ) + -(1 / 2))} := by
    rw [rowLabel, artinLabel_sum c₀ _ (d := fun _ => (X.withSpecial 1).rank)
      (fun j : Fin (X.m + 1) => twistL (artinPower F E ((j : ℕ) + -(1 / 2))) (X.withSpecial 1).rep)
      (fun _ => (X.withSpecial 1).pos)]
    · exact Finset.sum_congr rfl fun j _ => artinLabel_twist_block c₀ h₀ _ _
    · intro w b
      change Matrix.trace (A.val ((w, (artinNorm F E).diagonal w), b)).val = _
      rw [s.trace, hX, X.trace_diagonal]
      change X.weilTrace w * _ * Matrix.trace (b : Matrix (Fin 2) (Fin 2) ℂ) = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_twistL_artinPower, ArtinBlock.trace_withSpecial_one]
      have hp : (artinPower F E ((j : ℕ) + -(1 / 2)) w : ℂ) * ((artinNorm F E).half w : ℂ) =
          (artinPower F E ((j : ℕ) : ℝ) w : ℂ) := by
        change (((artinNorm F E).norm w ^ (((j : ℕ) : ℝ) + -(1 / 2)) : ℝ) : ℂ) *
          ((Real.sqrt ((artinNorm F E).norm w) : ℝ) : ℂ) =
            (((artinNorm F E).norm w ^ ((j : ℕ) : ℝ) : ℝ) : ℂ)
        rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add ((artinNorm F E).positive w)]
        norm_num
      rw [← hp]
      ring
  rw [hsrc, htgt]
  let R : TadicRectangle.{u, max u l} (fieldData F E) := ⟨ρ, hρ, 2, X.m.succPNat⟩
  have h1 : spehSegmentMultisegment (X.seg c₀) 2 = R.multisegment := by
    rw [hΓ]
    exact spehSegments_multiset ρ _ 2 _
  have h2 : ∑ j : Fin (X.m + 1), {((X.withSpecial 1).seg c₀).twist ((j : ℕ) + -(1 / 2))} =
      R.transpose.multisegment := by
    change _ = tadicMultisegment ρ (X.m + 1) 2 _
    refine sum_twist_eq_tadicMultisegment ρ _ 2 _ _ _ rfl ?_
    rw [ArtinBlock.seg_withSpecial_base, hΓ]
    change ρ.twist (0 - ((((X.m + 1 : ℕ) : ℝ) - 1) / 2)) = _
    congr 1
    push_cast
    ring
  rw [h1, h2]
  exact IsTadicTransposePair.single R

/-- The summed labels of a mixed family and of its swap form a transposed pair of sums of
Tadić rectangles on unitary cuspidal data. -/
theorem rowLabels_isTadicTransposePair (h₀ : IsSupercuspidalCorrespondence _ c₀) {n : ℕ}
    {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : Shape (X k)) (hd : ∀ j, 0 < d j) :
    IsTadicTransposePair (∑ j, rowLabel c₀ (X j)) (∑ j, rowLabel c₀ (swapRep (X j))) := by
  refine IsTadicTransposePair.sum fun j => ?_
  by_cases h : j = k
  · subst h
    exact rowLabel_shape c₀ h₀ hshape
  · exact rowLabel_tempered c₀ h₀ (X j) (hd j) (htemp j h)

/-- Indexed form of `rowLabels_isTadicTransposePair`. -/
theorem rowLabels_tadic (h₀ : IsSupercuspidalCorrespondence _ c₀) {n : ℕ}
    {d : Fin n → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n)
    (htemp : ∀ j, j ≠ k → TemperedA (X j)) (hshape : Shape (X k)) (hd : ∀ j, 0 < d j) :
    ∃ (r : ℕ) (ρ : Fin r → (fieldData F E).CuspidalDatum.{max u l, u}) (A B : Fin r → ℕ)
      (hA : ∀ i, 0 < A i) (hB : ∀ i, 0 < B i), (∀ i, (ρ i).IsUnitary) ∧
      ∑ j, rowLabel c₀ (X j) = ∑ i, tadicMultisegment (ρ i) (B i) (A i) (hA i) ∧
      ∑ j, rowLabel c₀ (swapRep (X j)) = ∑ i, tadicMultisegment (ρ i) (A i) (B i) (hB i) :=
  (rowLabels_isTadicTransposePair c₀ h₀ X k htemp hshape hd).exists_fin

end Langlands.Endoscopy.CoTempered.MixedOperators
