import Langlands.Endoscopy.GenericIntertwining.TwoBlockJacquetTest
import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.CellSection

/-! # Jacquet cells on boxes of small off-diagonal entries

The mass of the set of points of an upper block radical whose off-diagonal entries lie in a
measurable set `S ∋ 0`, for the product of copies of one scalar measure, and the value of a
Jacquet family on a section whose values on `long⁻¹ N` are a fixed vector on that set and zero
elsewhere. -/

noncomputable section

open MeasureTheory Set

namespace Langlands.GeneralLinear.BlockShape

universe u

variable {n : ℕ} (B : BlockShape n) (R : Type u) [CommRing R]

/-- An element of the upper block radical has its off-diagonal entries in a set containing `0`
exactly when its radical coordinates lie in that set. -/
theorem offDiagonal_mem_iff_radicalCoordinates (S : Set R) (hS0 : (0 : R) ∈ S)
    (u : B.unipotentRadical R) :
    (∀ x y, x ≠ y → u.val.val x y ∈ S) ↔ ∀ ij a b, B.radicalCoordinates R u ij a b ∈ S := by
  have hu : B.radicalMatrix R (B.radicalCoordinates R u) = u.val.val :=
    congrArg (fun v : B.unipotentRadical R => v.val.val)
      ((B.radicalCoordinates R).symm_apply_apply u)
  constructor
  · intro h ij a b
    change u.val.val (B.index ij.val.1 a) (B.index ij.val.2 b) ∈ S
    refine h _ _ fun hxy => ?_
    have hσ : (⟨ij.val.1, a⟩ : B.Index) = ⟨ij.val.2, b⟩ := B.indexEquiv.injective hxy
    exact ij.property.ne (congrArg Sigma.fst hσ)
  · intro h x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    change u.val.val (B.index i a) (B.index j b) ∈ S
    rw [← hu]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [B.radicalMatrix_apply_upper R _ hij]
      exact h ⟨(i, j), hij⟩ a b
    · rw [B.radicalMatrix_apply_same R _ i]
      have hab : a ≠ b := fun hab => hxy (by rw [hab])
      simp only [hab, ↓reduceIte]
      exact hS0
    · rw [B.radicalMatrix_apply_lower R _ hji]
      exact hS0

variable [MeasurableSpace R] [MeasurableSpace (B.unipotentRadical R)]
  [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
  [BorelSpace R] [BorelSpace (B.unipotentRadical R)]

/-- The scalar entry measure of the set of radical elements with off-diagonal entries in `S` is
`μ(S)` to the number of radical coordinates. -/
theorem radicalEntryMeasure_offDiagonal (S : Set R) (hS0 : (0 : R) ∈ S) (hS : MeasurableSet S)
    (μ : Measure R) [SigmaFinite μ] :
    B.radicalEntryMeasure R μ {u | ∀ x y, x ≠ y → u.val.val x y ∈ S} =
      μ S ^ B.radicalEntryDimension := by
  have hblock (ij : B.UpperPair) :
      B.radicalBlockEntryMeasure R μ ij {X | ∀ a b, X a b ∈ S} =
        μ S ^ (B.size ij.val.1 * B.size ij.val.2) := by
    let rows := Fin (B.size ij.val.1)
    let cols := Fin (B.size ij.val.2)
    let S' : Set (cols → R) := univ.pi (fun _ : cols => S)
    have hS' : {X : rows → cols → R | ∀ a b, X a b ∈ S} =
        univ.pi (fun _ : rows => S') := by
      ext X
      simp [S', Set.mem_pi]
    have hm : (Measure.pi fun _ : cols => μ) S' = μ S ^ B.size ij.val.2 := by
      rw [Measure.pi_pi]
      simp [cols]
    unfold radicalBlockEntryMeasure
    change (Measure.pi fun _ : rows => Measure.pi fun _ : cols => μ)
      {X : rows → cols → R | ∀ a b, X a b ∈ S} = _
    rw [hS', Measure.pi_pi]
    simp only [hm, Finset.prod_const, Finset.card_univ, rows, Fintype.card_fin, ← pow_mul,
      Nat.mul_comm (B.size ij.val.2)]
  let T (ij : B.UpperPair) : Set (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R) :=
    {X | ∀ a b, X a b ∈ S}
  have hT (ij : B.UpperPair) : MeasurableSet (T ij) := by
    simp only [T, Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => MeasurableSet.iInter fun b => Matrix.measurable_apply hS
  let e := B.radicalCoordinatesHomeomorph R
  let (ij : B.UpperPair) :
      SecondCountableTopology (Matrix (Fin (B.size ij.val.1)) (Fin (B.size ij.val.2)) R) :=
    inferInstanceAs (SecondCountableTopology (Fin (B.size ij.val.1) → Fin (B.size ij.val.2) → R))
  have hbox : MeasurableSet (univ.pi T) := MeasurableSet.univ_pi hT
  have hset : {u : B.unipotentRadical R | ∀ x y, x ≠ y → u.val.val x y ∈ S} =
      e ⁻¹' (univ.pi T) := by
    ext u
    change (∀ x y, x ≠ y → u.val.val x y ∈ S) ↔
      ∀ ij ∈ (univ : Set B.UpperPair), ∀ a b, B.radicalCoordinates R u ij a b ∈ S
    rw [B.offDiagonal_mem_iff_radicalCoordinates R S hS0 u]
    exact ⟨fun h ij _ => h ij, fun h ij => h ij (mem_univ ij)⟩
  unfold radicalEntryMeasure
  change ((Measure.pi (B.radicalBlockEntryMeasure R μ)).map e.symm) _ = _
  rw [hset, Measure.map_apply e.symm.measurable (e.measurable hbox), ← preimage_comp,
    e.self_comp_symm, preimage_id, Measure.pi_pi]
  calc ∏ ij, B.radicalBlockEntryMeasure R μ ij (T ij)
      = ∏ ij : B.UpperPair, μ S ^ (B.size ij.val.1 * B.size ij.val.2) :=
        Finset.prod_congr rfl fun ij _ => hblock ij
    _ = μ S ^ B.radicalEntryDimension := Finset.prod_pow_eq_pow_sum _ _ _

end Langlands.GeneralLinear.BlockShape

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {N : ℕ} {B : BlockShape N}

private theorem reverseRadical_map_one :
    (B.reverse.unipotentSubgroup F.Carrier).map (MulAut.conj 1).toMonoidHom =
      B.reverse.unipotentSubgroup F.Carrier := by
  ext g
  simp [Subgroup.mem_map]

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]

/-- The set of points of the Jacquet cell whose off-diagonal entries lie in `S` is
measurable. -/
theorem measurableSet_jacquetCell_offDiagonal {S : Set F.Carrier} (hS : MeasurableSet S) :
    MeasurableSet {n : (jacquetCell F B μ).domain |
      ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} := by
  have he : {n : (jacquetCell F B μ).domain |
      ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} =
      ⋂ x, ⋂ y, ⋂ (_ : x ≠ y),
        (fun n : (jacquetCell F B μ).domain => (n : GeneralLinear N F.Carrier) x y) ⁻¹' S := by
    ext n
    simp
  rw [he]
  refine MeasurableSet.iInter fun x => MeasurableSet.iInter fun y =>
    MeasurableSet.iInter fun _ => ?_
  exact ((Units.continuous_val.comp continuous_subtype_val).matrix_elem x y).measurable hS

/-- The mass, for the cell measure, of the points of the Jacquet cell whose off-diagonal
entries lie in `S`. -/
theorem jacquetCell_measure_offDiagonal {S : Set F.Carrier} (hS0 : (0 : F.Carrier) ∈ S)
    (hS : MeasurableSet S) :
    (jacquetCell F B μ).μ
        {n | ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} =
      μ S ^ B.reverse.radicalEntryDimension := by
  let U := B.reverse.unipotentSubgroup F.Carrier
  let e := B.reverse.conjugatedRadicalEquiv F.Carrier 1 U reverseRadical_map_one
  change (B.reverse.conjugatedRadicalMeasure F.Carrier 1 U reverseRadical_map_one μ 1)
      {n : U | ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} = _
  unfold BlockShape.conjugatedRadicalMeasure
  rw [one_smul]
  refine (Measure.map_apply (show Measurable e from e.continuous.measurable)
    (measurableSet_jacquetCell_offDiagonal (B := B) (μ := μ) hS)).trans ?_
  have hpre : e ⁻¹' {n : U | ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} =
      {u | ∀ x y, x ≠ y → u.val.val x y ∈ S} := by
    ext u
    change (∀ x y, x ≠ y → (e u : GeneralLinear N F.Carrier) x y ∈ S) ↔ _
    rw [BlockShape.conjugatedRadicalEquiv_val]
    simp only [one_mul, inv_one, mul_one]
    exact Iff.rfl
  exact (congrArg (B.reverse.radicalEntryMeasure F.Carrier μ) hpre).trans
    (B.reverse.radicalEntryMeasure_offDiagonal F.Carrier S hS0 hS μ)

/-- A point of the Jacquet cell with off-diagonal entries in a subset of the integers lies in
the maximal compact subgroup. -/
theorem mem_maximalCompact_of_offDiagonal {S : Set F.Carrier} (hS0 : (0 : F.Carrier) ∈ S)
    (hSO : S ⊆ (F.canonicalTopologicalData.Integers : Set F.Carrier))
    (n : (jacquetCell F B μ).domain)
    (hn : ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S) :
    (n : GeneralLinear N F.Carrier) ∈ maximalCompact F.canonicalTopologicalData N := by
  let U := B.reverse.unipotentSubgroup F.Carrier
  let e := B.reverse.conjugatedRadicalEquiv F.Carrier 1 U reverseRadical_map_one
  let u := e.symm n
  have hnu : (n : GeneralLinear N F.Carrier) = u.val.val := by
    have h := BlockShape.conjugatedRadicalEquiv_val B.reverse F.Carrier 1 U
      reverseRadical_map_one u
    rw [show e u = n from e.apply_symm_apply n] at h
    simpa using h
  have hrc : B.reverse.radicalMatrix F.Carrier (B.reverse.radicalCoordinates F.Carrier u) =
      u.val.val :=
    congrArg (fun v : B.reverse.unipotentRadical F.Carrier => v.val.val)
      ((B.reverse.radicalCoordinates F.Carrier).symm_apply_apply u)
  have hu : ∀ x y, x ≠ y → u.val.val x y ∈ S := by
    rw [← hnu]
    exact hn
  rw [hnu, ← hrc]
  apply (B.reverse.radicalMatrix_mem_integralSubgroup_iff F.Carrier
    F.canonicalTopologicalData.Integers _).mpr
  intro ij a b
  exact hSO ((B.reverse.offDiagonal_mem_iff_radicalCoordinates F.Carrier S hS0 u).mp hu ij a b)

/-- The Whittaker character is trivial on the points of the Jacquet cell whose off-diagonal
entries lie in a set on which `ψ` is trivial. -/
theorem entrywiseCharacter_of_offDiagonal {ψ : UnitaryAdditiveCharacter F.Carrier}
    {S : Set F.Carrier} (hSψ : ∀ x ∈ S, ψ.complex x = 1)
    (n : (jacquetCell F B μ).domain)
    (hn : ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S) :
    entrywiseCharacter ψ.complex N (Subgroup.inclusion (jacquetCell F B μ).le n) = 1 := by
  apply Units.ext
  rw [entrywiseCharacter_apply, Units.val_one]
  refine Finset.prod_eq_one fun a _ => Finset.prod_eq_one fun b _ => ?_
  split_ifs with hab
  · have hne : a ≠ b := fun h => by rw [h] at hab; omega
    exact hSψ _ (hn a b hne)
  · rfl

namespace JacquetFamily

variable {π : Blocks.{u,v} F.canonicalTopologicalData B}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
    ((standard F B).ind (leviAction F B π s))}

set_option maxHeartbeats 1000000 in
open Classical in
/-- On a section whose values on `long⁻¹ n`, for `n` in the Jacquet cell, are `w` when the
off-diagonal entries of `n` lie in `S` and zero otherwise, the Jacquet family takes the value
`μ(S)^d ω(w)`, with `d` the number of radical coordinates. Here `S ∋ 0` is a measurable subset of
the integers of finite measure on which `ψ` is trivial. -/
theorem eval_test_offDiagonal (h : JacquetFamily F B π ψ μ ω Ω) (s : Fin B.length → ℂ)
    (f₀ : (standard F B).sections (leviAction F B π s))
    {S : Set F.Carrier} (hS0 : (0 : F.Carrier) ∈ S)
    (hSO : S ⊆ (F.canonicalTopologicalData.Integers : Set F.Carrier))
    (hSψ : ∀ x ∈ S, ψ.complex x = 1) (hS : MeasurableSet S) (hSf : μ S ≠ ⊤)
    (w : BlockTensor F.canonicalTopologicalData B π)
    (h0 : ∀ n : (jacquetCell F B μ).domain,
      (standard F B).eval (leviAction F B π s) f₀ ((long F B)⁻¹ * n) =
        if (∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S) then w else 0) :
    (Ω s).val f₀ = ((μ.real S ^ B.reverse.radicalEntryDimension : ℝ) : ℂ) * ω w := by
  have hK : ∀ n ∈ {n : (jacquetCell F B μ).domain |
      ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S},
      (long F B)⁻¹ * (n : GeneralLinear N F.Carrier) ∈
        maximalCompact F.canonicalTopologicalData N := fun n hn =>
    (maximalCompact F.canonicalTopologicalData N).mul_mem
      (inv_mem (long_mem_maximalCompact F B)) (mem_maximalCompact_of_offDiagonal hS0 hSO n hn)
  have hχ : ∀ n ∈ {n : (jacquetCell F B μ).domain |
      ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S},
      entrywiseCharacter ψ.complex N (Subgroup.inclusion (jacquetCell F B μ).le n) = 1 :=
    fun n hn => entrywiseCharacter_of_offDiagonal hSψ n hn
  have hmass := jacquetCell_measure_offDiagonal (B := B) (μ := μ) hS0 hS
  have hfin : (jacquetCell F B μ).μ
      {n | ∀ x y, x ≠ y → (n : GeneralLinear N F.Carrier) x y ∈ S} ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.pow_ne_top hSf
  rw [h.eval_test s f₀ hK hχ w
      (fun n => (h0 n).trans (by congr))
      (measurableSet_jacquetCell_offDiagonal hS) hfin,
    measureReal_def, hmass, ENNReal.toReal_pow]
  rfl

end JacquetFamily

end Langlands.Endoscopy.GenericIntertwining.BlockModels
