import Langlands.Endoscopy.UntwistedGL.EqualExponentStatement
import Langlands.Endoscopy.TwistedGL.StandardEndomorphismProof
import Langlands.Endoscopy.TwistedGL.LeftRectangleProof
import Langlands.Endoscopy.GenericIntertwining.BlockWhittakerReindex
import Langlands.Endoscopy.GenericIntertwining.BlockTwistedReduction
import Langlands.Representation.NormalizedIntertwining.SegmentRunMergeFactor

/-! # The equal-exponent identity from Jacquet and shift comparisons -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis Whittaker TwistedGL
  GenericIntertwining.BlockModels GenericIntertwining.BlockLine MeasureTheory
open GenericIntertwining (Flat JacquetCell)

universe u v

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩

variable {n : ℕ} {B D : BlockShape n} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π' π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "𝕋" => F.canonicalTopologicalData
local notation "U₀" => upperUnipotent n F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex n

/-- Two Jacquet families agree after inducing the block equivalences
if their inducing forms agree. The initial chambers need only overlap. -/
private theorem jacquet_blocks (e : BlockEquivalences 𝕋 B π' π)
    {ω : Module.Dual ℂ (BlockTensor 𝕋 B π)} {ω' : Module.Dual ℂ (BlockTensor 𝕋 B π')}
    {Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π' s))}
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F B π' ψ ν.val.measure ω' Ω')
    (he : ∀ x, ω (PiTensorProduct.map (fun i => (e i).toLinearMap) x) = ω' x)
    (f : induced 𝕋 B π' 0) :
    (Ω 0).val (source F B π 0 (induceBlocks 𝕋 B π' π e 0 f)) =
      (Ω' 0).val (source F B π' 0 f) := by
  let d : Fin B.length → ℂ := fun i => -(i.val : ℂ)
  have hd : StrictAnti (fun i => (d i).re) := by
    intro i j hij
    simp only [d, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  obtain ⟨A, ha, hA⟩ := hΩ.continues_origin d hd
  obtain ⟨A', ha', hA'⟩ := hΩ'.continues_origin d hd
  obtain ⟨t, ht, ht'⟩ := (hA.and hA').exists
  let S := fun s => extendParameterEquiv π' 0 s f
  let Y := fun s => source F B π' s (S s)
  let Z := fun s => source F B π s (induceBlocks 𝕋 B π' π e s (S s))
  have hZ (s : Fin B.length → ℂ) (g : GeneralLinear n F.Carrier) :
      (standard F B).eval (leviAction F B π s) (Z s) g =
        PiTensorProduct.map (fun i => (e i).toLinearMap)
          ((standard F B).eval (leviAction F B π' s) (Y s) g) := by
    dsimp only [Z, Y]
    rw [source_eval, source_eval]
    rfl
  have hf := flat_source_extend.{u,v} (π := π') (parameter d) f
  have hg : Flat (standard F B) (maximalCompact 𝕋 n)
      (fun z => leviAction F B π (parameter d z)) (fun z => Z (parameter d z)) := by
    intro z k hk
    rw [hZ, hZ]
    exact congrArg _ (hf z k hk)
  have h0 : (Ω (parameter d 0)).val (Z (parameter d 0)) =
      (Ω' (parameter d 0)).val (Y (parameter d 0)) := by
    apply (ha.analytic _ hg).eqOn_of_preconnected_of_eventuallyEq
      (ha'.analytic _ hf) ha.connected (ha.region ht) _ ha.zero
    filter_upwards [ha.openRegion.mem_nhds ht, ha'.openRegion.mem_nhds ht'] with z hz hz'
    refine (ha.integral z hz (Z (parameter d z))).2.symm.trans (Eq.trans ?_
      (ha'.integral z hz' (Y (parameter d z))).2)
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun a => by simp only [JacquetCell.integrand, hZ, he]
  have hdz : parameter d 0 = 0 := by ext i; simp [parameter]
  have hS : S 0 = f := compactRestriction_injective 0 (compactRestriction_extendParameterEquiv 0 0 f)
  rw [hdz] at h0
  simpa only [Z, Y, hS] using h0

/-- Also allow the permuted family to be given on its literal reordered shape. -/
private theorem jacquet_cast (e : BlockEquivalences 𝕋 B π' π)
    {τ : Blocks.{u,max u v} 𝕋 D} (h : D = B) (hτ : HEq τ π')
    {ω : Module.Dual ℂ (BlockTensor 𝕋 B π)} {ω' : Module.Dual ℂ (BlockTensor 𝕋 D τ)}
    {Ω : ∀ s, functionals U₀ χ₀ ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals U₀ χ₀ ((standard F D).ind (leviAction F D τ s))}
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F D τ ψ ν.val.measure ω' Ω')
    (he : ∀ x, ω (PiTensorProduct.map (fun i => (e i).toLinearMap)
      (blockTensorCast 𝕋 h hτ x)) = ω' x)
    (hz : HEq (0 : Fin D.length → ℂ) (0 : Fin B.length → ℂ)) (f : induced 𝕋 D τ 0) :
    (Ω 0).val (source F B π 0 (induceBlocks 𝕋 B π' π e 0 (inducedCast 𝕋 h hτ hz f))) =
      (Ω' 0).val (source F D τ 0 f) := by
  subst D
  have hτ' := eq_of_heq hτ
  subst τ
  exact jacquet_blocks.{u,v} (ν := ν) (π := π) (π' := π') e hΩ hΩ' he f

/-- At zero the endomorphism is scalar, and its value against the
nonzero Jacquet functional determines the scalar. -/
private theorem at_zero (hj : JacquetExistence.{u,max u v}) (hc : ChamberCoefficient.{u,v})
    (hn : 0 < n) (e : BlockEquivalences 𝕋 B π' π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (𝕋).IsTempered (π i).representation)
    (hw : ∀ i, Classification.RankIso (π i) (π (w i)))
    (hl : LeviNormalized.{u,v} F ψ B π' π w e)
    {A : InducedMap 𝕋 B π 0 π' 0} (hA : IsNormalizedTo.{u,v} F ψ ν w A) :
    ∀ x, induceBlocks 𝕋 B π' π e 0 (A x) = x := by
  obtain ⟨h, hτ, ω, hω, he⟩ := hl
  obtain ⟨_, _, _, R, hR, rfl⟩ := hA
  obtain ⟨Ω, hΩ⟩ := hj F B π ψ ν.val.measure ω.val hπ hω ω.property
  obtain ⟨Ω', hΩ'⟩ := hj F (permutedShape B w) (permutedBlocks w π) ψ ν.val.measure
    (permutedDual π w ω.val) (fun i => hπ (w⁻¹ i)) (permutedDual_ne_zero π w ω.val hω)
    (permutedDual_mem π w ω.val ψ.complex ω.property)
  have hstable := ChamberCoefficient.stable.{u,v} (π := π) (w := w) (ω := ω) (ν := ν)
    (Ω := Ω) (Ω' := Ω') hc hπ hw hω hΩ hΩ' hR
  let C := inducedCast 𝕋 h hτ (show HEq (permutedParameter (B := B) w 0)
    (0 : Fin B.length → ℂ) from HEq.rfl)
  let L := (induceBlocks 𝕋 B π' π e 0).comp (C.toIntertwiningMap.comp R)
  have hfix (f : induced 𝕋 B π 0) :
      (Ω 0).val (source F B π 0 (L f)) = (Ω 0).val (source F B π 0 f) := by
    refine Eq.trans ?_ (hstable f)
    refine jacquet_cast.{u,v} (ν := ν) (π' := π') (π := π) e h hτ hΩ hΩ' ?_ HEq.rfl (R f)
    intro x
    obtain ⟨y, rfl⟩ := (tensorReindex π w).surjective x
    exact (he y).trans (permutedDual_apply π w ω.val y).symm
  obtain ⟨a, ha, -⟩ := standardEndomorphism.{u,v} F 𝕋 hn B π 0 hπ (by simp [Antitone]) L
  have hne : ∃ y, (Ω 0).val y ≠ 0 := by
    by_contra! hz
    exact hΩ.nonzero 0 (LinearMap.ext hz)
  obtain ⟨y, hy⟩ := hne
  obtain ⟨f, rfl⟩ := (source F B π 0).toLinearEquiv.surjective y
  have hscalar := hfix f
  rw [ha, map_smul, map_smul, smul_eq_mul] at hscalar
  have ha1 : a = 1 := mul_right_cancel₀ hy (hscalar.trans (one_mul _).symm)
  intro x
  exact (ha x).trans (by rw [ha1, one_smul])

/-- Normalized values at the two parameters have the same effect on
compact restrictions, including the block equivalences. -/
theorem equalExponentReduction : EqualExponentReductionStatement.{u,v} := by
  intro hj hc hs p _ F ψ ν n hn B π' π w e s
  let T := F.canonicalTopologicalData
  intro hπ hw hws hInv hl
  obtain ⟨⟨A, hA, -⟩, ⟨R, hR, -⟩, hshift⟩ := hs p F ψ ν n B π
    (fun i => ⟨(hπ i).1, (hπ i).2.isAdmissible, (hπ i).2⟩) w s hInv
  obtain ⟨h, hτ, -⟩ := id hl
  have hz : HEq (permutedParameter (B := B) w 0) (0 : Fin B.length → ℂ) := HEq.rfl
  let A' := (inducedCast T h hτ hz).toIntertwiningMap.comp A
  let R' := (inducedCast T h hτ (heq_of_eq hws)).toIntertwiningMap.comp R
  have hA' : IsNormalizedTo.{u,v} F ψ ν w A' := ⟨h, hτ, hz, A, hA, rfl⟩
  have hR' : IsNormalizedTo.{u,v} F ψ ν w R' := ⟨h, hτ, heq_of_eq hws, R, hR, rfl⟩
  have hid := at_zero.{u,v} hj hc hn e hπ hw hl hA'
  refine ⟨⟨R', hR', fun _ hr => IsNormalizedTo.unique hr hR'⟩, fun M hM => ?_⟩
  rw [IsNormalizedTo.unique hM hR']
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (extendParameterEquiv π 0 s).surjective x
  change induceBlocks T B π' π e s
    (inducedCast T h hτ (heq_of_eq hws) (R (extendParameterEquiv π 0 s f))) =
      extendParameterEquiv π 0 s f
  have h0 := congrArg (compactRestriction (π := π) (s := 0)) (hid f)
  change compactRestriction (induceBlocks T B π' π e 0 (inducedCast T h hτ hz (A f))) =
    compactRestriction f at h0
  apply compactRestriction_injective
  rw [hshift A R hA hR, compactRestriction_extendParameterEquiv]
  unfold induceBlocks at h0 ⊢
  rw [compactRestriction_inducedBlockMap, compactRestriction_inducedCast] at h0 ⊢
  rw [compactRestriction_extendParameterEquiv]
  exact h0

end Langlands.Endoscopy.UntwistedGL
