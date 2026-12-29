import Langlands.Endoscopy.GenericIntertwining.BlockJacquetCocycle
import Langlands.Endoscopy.GenericIntertwining.BlockTemperedTests
import Langlands.Representation.Classification.BernsteinUnitaryProductIrreducibilityProof
import Langlands.Representation.NormalizedIntertwining.TemperedLeviCoefficientBound
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport
import Langlands.Representation.Smooth.Schur.Proof

noncomputable section
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining BlockModels Whittaker HarmonicAnalysis Classification
universe u v z

/-- A single nonzero functional detects intertwiners into an irreducible target. -/
theorem ext_of_target_form {G V W : Type*} [Group G] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ V] [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hi : σ.IsIrreducible) {φ : Module.Dual ℂ W} (hn : φ ≠ 0)
    {A C : ρ.IntertwiningMap σ} (he : ∀ f, φ (A f) = φ (C f)) : A = C := by
  apply sub_eq_zero.mp
  refine (Representation.IsIrreducible.surjective_or_eq_zero (A - C)).resolve_left ?_
  intro hs
  apply hn
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := hs y
  change φ (A f - C f) = 0
  exact (map_sub φ _ _).trans (sub_eq_zero.mpr (he f))

private theorem ext_of_one_evaluation {G V W : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [AddCommGroup W] [Module ℂ V] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (hi : ρ.IsIrreducible) (ha : IsAdmissible ρ)
    {A C : ρ.IntertwiningMap σ} (hb : Function.Bijective C)
    {φ : Module.Dual ℂ W} {x : V} (hn : φ (C x) ≠ 0) (he : φ (A x) = φ (C x)) :
    A = C := by
  let e := C.ofBijective hb
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism ρ ha hi
    (e.symm.toIntertwiningMap.comp A)
  have hs (y : V) : A y = c • C y := by
    apply e.symm.injective
    have h := congrArg (fun t : ρ.IntertwiningMap ρ => t y) hc
    change e.symm (A y) = c • y at h
    change e.symm (A y) = e.symm (c • e y)
    rw [map_smul, Representation.Equiv.symm_apply_apply, h]
  have h1 : c = 1 := by
    rw [hs x, map_smul] at he
    exact smul_left_injective ℂ hn (he.trans (one_smul _ _).symm)
  exact Representation.IntertwiningMap.ext (LinearMap.ext fun y => (hs y).trans (by rw [h1, one_smul]; rfl))

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance characterFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance characterFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance characterGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance characterGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance characterCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
    {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F (permutedShape B w)).ind (leviAction F (permutedShape B w) (permutedBlocks w π) s))}
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "sp" s => permutedParameter w s

variable (π Ω) in
/-- The Jacquet functional at the tempered point on the native induced representation. -/
abbrev jacquetAtZero : Module.Dual ℂ (induced T₀ B π 0) :=
  jacquetEval (π := π) (ψ := ψ) Ω 0

variable (ν π ω Ω) in
/-- A unit Jacquet evaluation with compactly supported scalar restriction,
chosen on the original induction independently of any permutation. -/
structure UnitCellTest where
  vector : induced T₀ B π 0
  compact : vector ∈ compactCellSections (π := π) ψ ν.val.measure ω 0
  unit : jacquetAtZero (ψ := ψ) π Ω vector = 1

theorem unitCellTest_exists (hn : ω ≠ 0) (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω) :
    Nonempty (UnitCellTest ν π ω Ω) := by
  obtain ⟨x, hx, he⟩ := exists_compactCell_test (π := π) hn hΩ 0
  let L := jacquetAtZero (ψ := ψ) π Ω
  have h : L x ≠ 0 := he
  refine ⟨⟨(L x)⁻¹ • x, (compactCellSections (π := π) ψ ν.val.measure ω 0).smul_mem _ hx, ?_⟩⟩
  change L ((L x)⁻¹ • x) = 1
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]

theorem jacquetAtZero_ne (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω) :
    jacquetAtZero (ψ := ψ) π Ω ≠ 0 := by
  intro h
  apply hΩ.nonzero 0
  refine LinearMap.ext fun y => ?_
  obtain ⟨f, rfl⟩ := (source F B π 0).toLinearEquiv.surjective y
  exact DFunLike.congr_fun h f

theorem tempered_product_irreducible
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation) :
    (induced T₀ B π 0).representation.IsIrreducible := by
  refine (bernsteinUnitaryProductIrreducibility.{u,v} F T₀ N B (twistedBlocks T₀ B π 0) ?_).1
  intro i
  rw [TemperedStrict.twistedBlocks_zero_representation F B π i]
  exact ⟨(hπ i).1, glTemperedUnitarity.{u,max u v} p F T₀ (B.size i)
    (B.positive i) (π i) (π i).representation (hπ i).1 (hπ i).2⟩

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F (permutedShape B w) (permutedBlocks w π) ψ ν.val.measure
      (permutedDual π w ω) Ω')
include hπ hn hω hΩ hΩ'

theorem jacquet_iff (A : InducedMap T₀ B π 0 π' (sp 0)) :
    (∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A f) = jacquetAtZero (ψ := ψ) π Ω f) ↔ A = X.jacquetValue := by
  have he := X.jacquetValue_preserves hπ hn hω hΩ hΩ'
  refine ⟨fun h => ?_, fun h => h.symm ▸ he⟩
  have hi := tempered_product_irreducible (π := π') (B := A₀) (fun i => hπ (w⁻¹ i))
  exact ext_of_target_form hi (jacquetAtZero_ne (ν := ν) hΩ')
    (fun f => (h f).trans (he f).symm)

theorem jacquet_single_iff (A : InducedMap T₀ B π 0 π' (sp 0))
    {x : induced T₀ B π 0} (hx : jacquetAtZero (ψ := ψ) π Ω x ≠ 0) :
    jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A x) = jacquetAtZero (ψ := ψ) π Ω x ↔
      A = X.jacquetValue := by
  have he := (X.jacquet_iff hπ hn hω hΩ hΩ' _).mpr rfl x
  refine ⟨fun h => ?_, fun h => h.symm ▸ he⟩
  have ha := induced_isAdmissible T₀ (B := B) (π := π) (fun i => (hπ i).2.isAdmissible) 0
  exact ext_of_one_evaluation (tempered_product_irreducible hπ) ha
    (X.jacquetValue_bijective hπ) (φ := jacquetAtZero (B := A₀) (ψ := ψ) π' Ω') (x := x)
    (he.symm ▸ hx) (h.trans he.symm)

theorem exists_unique_jacquet :
    ∃! A : InducedMap T₀ B π 0 π' (sp 0),
      ∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A f) = jacquetAtZero (ψ := ψ) π Ω f := by
  obtain ⟨W, _⟩ := exists_of_tempered.{u,v} ν w hπ
  exact ⟨W.jacquetValue, (W.jacquet_iff hπ hn hω hΩ hΩ' _).mpr rfl,
    fun A => (W.jacquet_iff hπ hn hω hΩ hΩ' A).mp⟩

set_option maxHeartbeats 4500000 in
theorem unit_test_iff (t : UnitCellTest (B := B) (ψ := ψ) ν π ω Ω) (A : InducedMap T₀ B π 0 π' (sp 0)) :
    jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A t.vector) = 1 ↔
      ∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A f) = jacquetAtZero (ψ := ψ) π Ω f := by
  obtain ⟨W, _⟩ := exists_of_tempered.{u,v} ν w hπ
  have hx : jacquetAtZero (ψ := ψ) π Ω t.vector ≠ 0 := (UnitCellTest.unit t).trans_ne one_ne_zero
  refine ⟨fun h => ?_, fun h => (h t.vector).trans t.unit⟩
  apply (W.jacquet_iff hπ hn hω hΩ hΩ' A).mpr
  exact (W.jacquet_single_iff hπ hn hω hΩ hΩ' A (x := t.vector) hx).mp (h.trans t.unit.symm)

theorem normalized_preserves_iff :
    (∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (X.R.value 0 f) = jacquetAtZero (ψ := ψ) π Ω f) ↔ X.residual = 1 := by
  refine (X.jacquet_iff hπ hn hω hΩ hΩ' (X.R.value 0)).trans ?_
  refine ⟨fun h => ?_, fun h => by rw [jacquetValue, h, one_smul]⟩
  have hz : X.jacquetValue = X.residual • X.jacquetValue :=
    calc X.jacquetValue = X.residual • X.R.value 0 := rfl
         _ = _ := congrArg (X.residual • ·) h
  have hne : X.jacquetValue ≠ 0 := by
    intro he
    apply jacquetAtZero_ne (ν := ν) hΩ
    refine LinearMap.ext fun f => ?_
    have hf := X.jacquetValue_preserves hπ hn hω hΩ hΩ' f
    rw [he] at hf
    exact hf.symm.trans (map_zero (jacquetAtZero (B := A₀) (ψ := ψ) π' Ω'))
  exact smul_left_injective ℂ hne (hz.symm.trans (one_smul _ _).symm)

omit hπ hn hω hΩ hΩ' in
private theorem normalized_of_eq (A : InducedMap T₀ B π 0 π' (sp 0))
    (h : X.jacquetValue = X.R.value 0) :
    A = X.jacquetValue ↔ IsNormalizedValue.{u,v} F ψ ν w π 0 A := by
  rw [h]
  exact ⟨fun e => e.symm ▸ X.presentation.value, fun ha => ha.unique X.presentation.value⟩

theorem stable_characterization (hw : ∀ i, RankIso (π i) (π (w i)))
    (A : InducedMap T₀ B π 0 π' (sp 0)) :
    (∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A f) = jacquetAtZero (ψ := ψ) π Ω f) ↔
      IsNormalizedValue.{u,v} F ψ ν w π 0 A := by
  obtain ⟨W, _⟩ := exists_of_tempered.{u,v} ν w hπ
  exact (W.jacquet_iff hπ hn hω hΩ hΩ' A).trans (W.normalized_of_eq A (W.jacquetValue_of_stable hπ hw))

theorem twisted_characterization {K : Type z} [Field K] [Algebra K F.Carrier]
    (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1) (hcont : Continuous c)
    (hw : ∀ i, RankIso (π i) (SmoothRep.pullback
      (glTwistContinuous c (B.size (w i).rev) hc hcont) (π (w i).rev)))
    (A : InducedMap T₀ B π 0 π' (sp 0)) :
    (∀ f, jacquetAtZero (B := A₀) (ψ := ψ) π' Ω' (A f) = jacquetAtZero (ψ := ψ) π Ω f) ↔
      IsNormalizedValue.{u,v} F ψ ν w π 0 A := by
  obtain ⟨W, _⟩ := exists_of_tempered.{u,v} ν w hπ
  exact (W.jacquet_iff hπ hn hω hΩ hΩ' A).trans
    (W.normalized_of_eq A (W.jacquetValue_of_twisted hπ c hc hcont hw))

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
