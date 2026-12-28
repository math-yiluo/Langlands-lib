import Langlands.Endoscopy.GenericIntertwining.BlockAdjunction
import Langlands.Endoscopy.GenericIntertwining.BlockCoefficientProof
import Langlands.Representation.NormalizedIntertwining.TitsSign
import Langlands.Representation.NormalizedIntertwining.AdjointReductionLemmas

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine
open GeneralLinear NormalizedIntertwining HarmonicAnalysis BlockModels Whittaker MeasureTheory
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance signedFieldMeasurable : MeasurableSpace F.Carrier := borel _
local instance signedFieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
local instance signedGroupMeasurable (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance signedGroupBorel (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance signedCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}

local notation "P₀" => standard F B
local notation "Q₀" => LeviParabolic.toParabolic (blockTarget F B w)
local notation "A₀" => permutedShape B w
local notation "E₀" => standard F A₀
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "τ'" => leviAction F A₀ π'
local notation "U₀" => upperUnipotent N F.Carrier
local notation "χ₀" => entrywiseCharacter ψ.complex N
local notation "r₀" => reverseWeylProduct (F := F) B w

variable (π w) in
/-- Return the common-Levi target to the permuted standard tensor model. -/
def toPermuted (s : Fin B.length → ℂ) :
    ((Q₀).ind (τ s)).IntertwiningMap ((E₀).ind (τ' (permutedParameter w s))) :=
  ((E₀).map (reindex F B w π s)).comp
    ((forwardTransport F B w).conjugator.left (τ s)).toIntertwiningMap

/-- The scalar left by the signed product on the original tensor. -/
def returnSign (B : BlockShape N) (w : Equiv.Perm (Fin B.length)) (c : Fin B.length → ℂ) : ℂ :=
  ∏ a ∈ permutationInversions B.length w, c a.1 ^ B.size a.2 * c a.2 ^ B.size a.1

namespace Operators
variable (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))

/-- The actual inversion product in the chamber coefficient. -/
def gammaProduct (s : Fin B.length → ℂ) :=
  ∏ a ∈ permutationInversions B.length w, pairGamma F X.L X.D X.e s a

theorem toPermuted_direct (s : Fin B.length → ℂ) (f : (P₀).sections (τ s)) :
    toPermuted π w s (X.direct s f) = source F A₀ π' (permutedParameter w s)
      (X.J.value s ((source F B π s).symm f)) := by
  let a := (forwardTransport F B w).conjugator.left (τ s)
  let b := reindex F B w π s
  let y := source F A₀ π' (permutedParameter w s) (X.J.value s ((source F B π s).symm f))
  change (E₀).map b (a (a.symm ((E₀).map b.symm y))) = y
  rw [Representation.Equiv.apply_symm_apply, Parabolic.map_map_symm]

local notation "A₁" => permutedShape A₀ w⁻¹
local notation "π''" => permutedBlocks w⁻¹ π'
local notation "sp" s => permutedParameter w s

private theorem atParameter_eval (s : Fin B.length → ℂ) (g : (P₀).sections (τ s))
    (x : GeneralLinear N F.Carrier) :
    (E₀).eval _ (atParameter X.J s g) x =
      (tensorReindex π w).symm (inducedEval (X.J.value s ((source F B π s).symm g)) x) := by
  obtain ⟨f, rfl⟩ := (source F B π s).surjective g
  erw [Representation.Equiv.symm_apply_apply (source F B π s) f]
  exact operator_eval F B w π s (X.J.value s) f x

/-- Both tensor reindexings cancel in the reverse direction. The residual
translation in the argument is the literal product of the signed lifts. -/
theorem opposite_eval (s : Fin B.length → ℂ) (g : (Q₀).sections (τ s))
    (x : GeneralLinear N F.Carrier) :
    tensorReindex π (w⁻¹ * w) ((P₀).eval _ (opposite π w Y s g) x) =
      inducedEval (Y.J.value (sp s) ((source F A₀ π' (sp s)).symm (toPermuted π w s g))) (r₀ * x) := by
  let y := Y.J.value (sp s) ((source F A₀ π' (sp s)).symm (toPermuted π w s g))
  let e := tensorReindex π w
  let e' := tensorReindex π' w⁻¹
  have he : (P₀).eval _ (opposite π w Y s g) x = e.symm (e'.symm (inducedEval y (r₀ * x))) := by
    rw [opposite, reverseEntry_eval]
    let j := pullbackEquiv (weyl F A₀ w⁻¹).levi.symm.toMonoidHom (reindex F B w π s).symm
    let f := atParameter Y.J (sp s) (toPermuted π w s g)
    change (standard F A₁).eval _ ((standard F A₁).map j f) (r₀ * x) = _
    rw [Parabolic.map_eval]
    exact (reindex_symm_apply F B w π s _).trans (congrArg e.symm
      (Y.atParameter_eval (sp s) (toPermuted π w s g) (r₀ * x)))
  rw [he]
  change tensorReindex π (w⁻¹ * w) (e.symm (e'.symm (inducedEval y (r₀ * x)))) = _
  have h (v : BlockTensor T₀ B π) : tensorReindex π (w⁻¹ * w) v = e' (e v) :=
    (PiTensorProduct.reindex_reindex w w⁻¹ v).symm
  rw [h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
    {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F B).ind (leviAction F B π s))}
    {Ω' : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
      ((standard F (permutedShape B w)).ind (leviAction F (permutedShape B w) (permutedBlocks w π) s))}

private theorem signed_value (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    {a : Equiv.Perm (Fin B.length)} (ha : a = 1)
    {Λ : ∀ s, functionals U₀ χ₀ ((standard F (permutedShape B a)).ind
      (leviAction F (permutedShape B a) (permutedBlocks a π) s))}
    (hΛ : JacquetFamily F (permutedShape B a) (permutedBlocks a π) ψ ν.val.measure
      (permutedDual π a ω) Λ)
    (c : Fin B.length → ℂ) (hc : ∀ i v, (π i).representation (-1) v = c i • v)
    (s : Fin B.length → ℂ) (f : (P₀).sections (τ s))
    (y : induced T₀ (permutedShape B a) (permutedBlocks a π) (permutedParameter a s))
    (he : ∀ x, tensorReindex π a ((P₀).eval _ f x) = inducedEval y (r₀ * x)) :
    (Ω s).val f = returnSign B w c * (Λ (permutedParameter a s)).val
      (source F (permutedShape B a) (permutedBlocks a π) (permutedParameter a s) y) := by
  subst a
  rw [permutedDual_one] at hΛ
  have hΛ' : Λ = Ω := hΛ.unique hΩ
  have hf : f = returnSign B w c • source F B π s y := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change (P₀).eval _ f x = returnSign B w c • (P₀).eval _ (source F B π s y) x
    rw [source_eval]
    have hx := he x
    change PiTensorProduct.reindex ℂ (fun i => (π i : Type (max u v))) (Equiv.refl _)
      ((P₀).eval _ f x) = _ at hx
    rw [PiTensorProduct.reindex_refl] at hx
    exact hx.trans (inducedEval_weylProduct_mul (T := T₀) (B := B) (π := π) (s := s) w c hc y x)
  rw [hf, map_smul, hΛ']
  rfl

theorem gamma_on_value (h : X.ChamberEquation Ω Ω') :
    ∃ b : ℝ, ∀ s, Chamber w b s → ∀ f : induced T₀ B π s,
      X.gammaProduct s * (Ω' (sp s)).val (source F A₀ π' (sp s) (X.J.value s f)) =
        (Ω s).val (source F B π s f) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := X.presentation.integral
  exact ⟨max a b, fun s hs => ha s (hs.mono (le_max_left _ _)) _
    (hb _ (hs.mono (le_max_right _ _))).2⟩

theorem gamma_direct (h : X.ChamberEquation Ω Ω') :
    ∃ b : ℝ, ∀ s, Chamber w b s → ∀ f : (P₀).sections (τ s),
      X.gammaProduct s * (Ω' (sp s)).val (toPermuted π w s (X.direct s f)) = (Ω s).val f := by
  obtain ⟨b, hb⟩ := X.gamma_on_value h
  refine ⟨b, fun s hs f => ?_⟩
  rw [toPermuted_direct, hb s hs, Representation.Equiv.apply_symm_apply]

theorem exists_chamber
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω) :
    ∃ Λ, JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Λ ∧
      X.ChamberEquation Ω Λ := by
  let := ν.val.isAddHaar
  obtain ⟨Λ, hΛ⟩ := jacquetExistence.{u,max u v} F A₀ π' ψ ν.val.measure
    (permutedDual π w ω) (fun i => hπ (w⁻¹ i)) (permutedDual_ne_zero π w ω hn)
    (permutedDual_mem π w ω ψ.complex hω)
  exact ⟨Λ, hΛ, chamberCoefficient.{u,v} F B ψ ν π w hπ ⟨ω, hω⟩ hn Ω Λ hΩ hΛ X⟩

set_option maxHeartbeats 3500000 in
/-- On the return integral the central sign is on the side of the source
functional. The coefficient is taken at the permuted parameter. -/
theorem gamma_opposite
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧ (T₀).IsTempered (π i).representation)
    (hn : ω ≠ 0)
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor T₀ B π 0).representation)
    (hΩ : JacquetFamily F B π ψ ν.val.measure ω Ω)
    (hΩ' : JacquetFamily F A₀ π' ψ ν.val.measure (permutedDual π w ω) Ω')
    (c : Fin B.length → ℂ) (hc : ∀ i v, (π i).representation (-1) v = c i • v) :
    ∃ b : ℝ, ∀ s, Chamber w⁻¹ b (sp s) → ∀ g : (Q₀).sections (τ s),
      Y.gammaProduct (sp s) * (Ω s).val (opposite π w Y s g) =
        returnSign B w c * (Ω' (sp s)).val (toPermuted π w s g) := by
  obtain ⟨Λ, hΛ, heq⟩ := Y.exists_chamber (ω := permutedDual π w ω) (Ω := Ω')
    (fun i => hπ (w⁻¹ i)) (permutedDual_ne_zero π w ω hn)
    (permutedDual_mem π w ω ψ.complex hω) hΩ'
  obtain ⟨b, hb⟩ := Y.gamma_on_value heq
  rw [permutedDual_mul] at hΛ
  refine ⟨b, fun s hs g => ?_⟩
  let z := (source F A₀ π' (sp s)).symm (toPermuted π w s g)
  have hv := signed_value (ν := ν) (w := w) (Ω := Ω) (π := π) (ω := ω) hΩ
    (a := w⁻¹ * w) (inv_mul_cancel w) (Λ := Λ) hΛ c hc s (opposite π w Y s g)
    (Y.J.value (sp s) z) (Y.opposite_eval s g)
  have hj := hb _ hs z
  unfold z at hj
  rw [Representation.Equiv.apply_symm_apply] at hj
  rw [hv, mul_left_comm]
  exact congrArg (returnSign B w c * ·) hj

end Operators
end Langlands.Endoscopy.GenericIntertwining.BlockLine
