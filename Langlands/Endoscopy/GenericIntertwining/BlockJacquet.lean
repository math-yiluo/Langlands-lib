import Langlands.Endoscopy.GenericIntertwining.BlockModels
import Langlands.Endoscopy.GenericIntertwining.BlockLimit
import Langlands.Group.GL.ConjugatedBlockRadicalMeasure
import Langlands.Group.GL.ReverseBlocks
import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts
import Langlands.Representation.Whittaker.GelfandGraev
import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData

/-! # The Jacquet integral on the standard GL block models -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open MeasureTheory HarmonicAnalysis Whittaker

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {N : ℕ} (B : BlockShape N)

/-- The longest relative permutation reverses the blocks, preserving order
within each block. Take its Tits lift in the source-to-target direction. -/
def long : GeneralLinear N F.Carrier := titsLift F B.reversePermutation.symm

theorem long_eq : long F B = (weyl F B Fin.revPerm).rep := by
  change titsLift F B.reversePermutation.symm = titsLift F (B.blockPermutation Fin.revPerm⁻¹)
  rfl

theorem mem_reverse (g : GeneralLinear N F.Carrier) :
    g ∈ B.reverse.unipotentSubgroup F.Carrier ↔
      (long F B)⁻¹ * g * long F B ∈ B.oppositeUnipotentSubgroup F.Carrier := by
  have hn := B.leviSubgroup_le_normalizer_oppositeUnipotentSubgroup F.Carrier
    ((B.leviSubgroup F.Carrier).inv_mem (titsSign_mem_leviSubgroup F B B.reversePermutation.symm))
  rw [← B.reverseMatrix_conj_mem_oppositeUnipotentSubgroup_iff]
  have hl : long F B = (B.reverseMatrix F.Carrier)⁻¹ * titsSign F B.reversePermutation.symm := by
    rw [BlockShape.reverseMatrix, permutation_inv]
    rfl
  rw [hl, mul_inv_rev, inv_inv]
  simpa only [MulAut.conj_apply, inv_inv, mul_assoc] using
    (Subgroup.mem_normalizer_iff.mp hn (MulAut.conj (B.reverseMatrix F.Carrier) g))

private theorem radical_map_one :
    (B.unipotentSubgroup F.Carrier).map (MulAut.conj 1).toMonoidHom =
      B.unipotentSubgroup F.Carrier := by
  ext g
  simp [Subgroup.mem_map]

variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]

/-- Product measure in the scalar entries of the reversed upper radical. -/
def jacquetCell : JacquetCell (upperUnipotent N F.Carrier) where
  opp := B.oppositeUnipotentSubgroup F.Carrier
  long := long F B
  domain := B.reverse.unipotentSubgroup F.Carrier
  mem_domain := mem_reverse F B
  le := B.reverse.unipotentSubgroup_le_upperUnipotent
  μ := B.reverse.conjugatedRadicalMeasure F.Carrier 1 _ (radical_map_one F B.reverse) μ 1
  haar := B.reverse.conjugatedRadicalMeasure_isHaar F.Carrier 1 _
    (radical_map_one F B.reverse) μ 1 one_ne_zero ENNReal.one_ne_top

open Filter BlockLine

/-- The whole parameter family is needed since the Weyl image of a
strictly decreasing direction need no longer be decreasing. -/
structure JacquetFamily (π : Blocks.{u,v} F.canonicalTopologicalData B)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (μ : Measure F.Carrier) [μ.IsAddHaarMeasure]
    (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π))
    (Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s))) : Prop where
  nonzero : ∀ s, (Ω s).val ≠ 0
  analytic : ∀ s d, ∀ f : ∀ z, (standard F B).sections (leviAction F B π (s + parameter d z)),
    Flat (standard F B) (maximalCompact F.canonicalTopologicalData N)
      (fun z => leviAction F B π (s + parameter d z)) f →
    AnalyticOnNhd ℂ (fun z => (Ω (s + parameter d z)).val (f z)) Set.univ
  continues : ∀ s d, StrictAnti (fun i => (d i : ℂ).re) → ∃ A,
    (jacquetCell F B μ).Continues (entrywiseCharacter ψ.complex N) (standard F B)
      (maximalCompact F.canonicalTopologicalData N)
      (fun z => leviAction F B π (s + parameter d z)) ω (fun z => Ω (s + parameter d z))
      Set.univ A ∧ ∀ᶠ t : ℝ in atTop, (t : ℂ) ∈ A

namespace JacquetFamily

variable {F B μ} {π : Blocks.{u,v} F.canonicalTopologicalData B}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {Ω Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
    ((standard F B).ind (leviAction F B π s))}

theorem continues_origin (h : JacquetFamily F B π ψ μ ω Ω) (d : Fin B.length → ℂ)
    (hd : StrictAnti (fun i => (d i).re)) : ∃ A,
    (jacquetCell F B μ).Continues (entrywiseCharacter ψ.complex N) (standard F B)
      (maximalCompact F.canonicalTopologicalData N)
      (fun z => leviAction F B π (parameter d z)) ω (fun z => Ω (parameter d z))
      Set.univ A ∧ ∀ᶠ t : ℝ in atTop, (t : ℂ) ∈ A := by
  have he : parameter d = fun z => 0 + parameter d z := funext fun z => (zero_add _).symm
  rw [he]
  exact h.continues 0 d hd

theorem analytic_origin (h : JacquetFamily F B π ψ μ ω Ω) (d : Fin B.length → ℂ) :
    ∀ f : ∀ z, (standard F B).sections (leviAction F B π (parameter d z)),
    Flat (standard F B) (maximalCompact F.canonicalTopologicalData N)
      (fun z => leviAction F B π (parameter d z)) f →
    AnalyticOnNhd ℂ (fun z => (Ω (parameter d z)).val (f z)) Set.univ := by
  have he : parameter d = fun z => 0 + parameter d z := funext fun z => (zero_add _).symm
  rw [he]
  exact h.analytic 0 d

/-- The initial regions may differ. Their intersection contains a real ray,
so uniqueness along one decreasing line through each parameter suffices. -/
theorem unique (h : JacquetFamily F B π ψ μ ω Ω) (h' : JacquetFamily F B π ψ μ ω Ω') :
    Ω = Ω' := by
  let d : Fin B.length → ℂ := fun i => -(i.val : ℂ)
  have hd : StrictAnti (fun i => (d i).re) := by
    intro i j hij
    simp only [d, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  funext s
  obtain ⟨A, ha, hA⟩ := h.continues s d hd
  obtain ⟨A', ha', hA'⟩ := h'.continues s d hd
  obtain ⟨t, ht, ht'⟩ := (hA.and hA').exists
  have hz : Ω (s + parameter d 0) = Ω' (s + parameter d 0) := by
    apply Subtype.ext
    apply LinearMap.ext
    intro f₀
    obtain ⟨f, hf, rfl⟩ := ha.lifts f₀
    apply (ha.analytic f hf).eqOn_of_preconnected_of_eventuallyEq
      (ha'.analytic f hf) ha.connected (ha.region ht) _ ha.zero
    filter_upwards [ha.openRegion.mem_nhds ht, ha'.openRegion.mem_nhds ht'] with z h₁ h₂
    exact (ha.integral z h₁ (f z)).2.symm.trans (ha'.integral z h₂ (f z)).2
  have he : s + parameter d 0 = s := by
    ext i
    simp [parameter]
  rwa [he] at hz

end JacquetFamily

end Langlands.Endoscopy.GenericIntertwining.BlockModels
