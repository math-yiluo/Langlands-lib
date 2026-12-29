import Langlands.Endoscopy.GenericIntertwining.BlockReturnInverse

noncomputable section
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
open Filter Topology
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators
open GeneralLinear NormalizedIntertwining BlockModels HarmonicAnalysis
universe u v
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean
local notation "T₀" => F.canonicalTopologicalData
local instance signedReturnCountable : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
variable {N : ℕ} {B : BlockShape N} {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {w : Equiv.Perm (Fin B.length)}
    (X : Operators.{u,v} ν w π)
    (Y : Operators.{u,v} (B := permutedShape B w) ν w⁻¹ (permutedBlocks w π))
local notation "P₀" => standard F B
local notation "Q₀" => LeviParabolic.toParabolic (blockTarget F B w)
local notation "A₀" => permutedShape B w
local notation "π'" => permutedBlocks w π
local notation "τ" => leviAction F B π
local notation "sp" s => permutedParameter w s
local notation "r₀" => reverseWeylProduct (F := F) B w
local notation "ref" s => (fun i => -conj (s i))

variable (π w) in
/-- Return using the inverse permutation's gamma-scaled integral. -/
def chamberReturn (s : Fin B.length → ℂ) :
    ((Q₀).ind (τ s)).IntertwiningMap ((P₀).ind (τ s)) :=
  (undoPermutation π s (inv_mul_cancel w)).comp ((toPermuted π' w⁻¹ (sp s)).comp
    ((Y.balancedDirect (sp s)).comp (toPermuted π w s)))

private theorem signed_section (c : Fin B.length → ℂ)
    (hc : ∀ i v, (π i).representation (-1) v = c i • v)
    (s : Fin B.length → ℂ) (g : (Q₀).sections (τ s)) :
    opposite π w Y s g = returnSign B w c • undoPermutation π s (inv_mul_cancel w)
      (toPermuted π' w⁻¹ (sp s) (Y.direct (sp s) (toPermuted π w s g))) := by
  let y := Y.J.value (sp s) ((source F A₀ π' (sp s)).symm (toPermuted π w s g))
  let u := inducedIdentityInv π s (inv_mul_cancel w) y
  have he : undoPermutation π s (inv_mul_cancel w)
      (toPermuted π' w⁻¹ (sp s) (Y.direct (sp s) (toPermuted π w s g))) = source F B π s u :=
    (congrArg (undoPermutation π s (inv_mul_cancel w))
      (Y.toPermuted_direct (sp s) (toPermuted π w s g))).trans
      (undoPermutation_source s (inv_mul_cancel w) y)
  rw [he]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change (P₀).eval _ (opposite π w Y s g) x = returnSign B w c • (P₀).eval _ (source F B π s u) x
  rw [source_eval]
  have hx : (P₀).eval _ (opposite π w Y s g) x = inducedEval u (r₀ * x) :=
    (tensorReindex π (w⁻¹ * w)).injective ((Y.opposite_eval s g x).trans
      (tensorReindex_inducedEval_inducedIdentityInv π s (inv_mul_cancel w) y (r₀ * x)).symm)
  exact hx.trans (inducedEval_weylProduct_mul (T := T₀) (B := B) (π := π) (s := s) w c hc u x)

theorem chamberReturn_apply (s : Fin B.length → ℂ) (g : (Q₀).sections (τ s)) :
    chamberReturn π w Y s g = Y.gammaProduct (sp s) • undoPermutation π s (inv_mul_cancel w)
      (toPermuted π' w⁻¹ (sp s) (Y.direct (sp s) (toPermuted π w s g))) := by
  let l := (undoPermutation π s (inv_mul_cancel w)).comp (toPermuted π' w⁻¹ (sp s))
  exact map_smul l (Y.gammaProduct (sp s)) (Y.direct (sp s) (toPermuted π w s g))

variable (hπ : ∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation)
include hπ

/-- The two central factors cancel at the level of sections. -/
theorem balancedOpposite_eq (s : Fin B.length → ℂ) :
    X.balancedOpposite Y s = chamberReturn π w Y (ref s) := by
  choose c hc _ using fun i => exists_centralSign (T := T₀) (π i)
    ⟨(hπ i).1, (hπ i).2.isAdmissible⟩
    (glTemperedUnitarity.{u,max u v} p F T₀ (B.size i) (B.positive i) (π i)
      (π i).representation (hπ i).1 (hπ i).2)
  have hγ := (X.gamma_reflected Y hπ c hc s).2
  refine Representation.IntertwiningMap.ext (LinearMap.ext fun g => ?_)
  change conj (X.gammaProduct s) • opposite π w Y (ref s) g = chamberReturn π w Y (ref s) g
  rw [signed_section Y c hc, chamberReturn_apply, hγ, smul_smul, mul_comm]

omit hπ in
theorem chamberReturn_regular {s : Fin B.length → ℂ} (hj : Y.J.IsRegularAt (sp s))
    (hr : Y.R.IsRegularAt (sp s)) : chamberReturn π w Y s = regularReturn π w Y s := by
  unfold chamberReturn regularReturn
  rw [Y.balancedDirect_eq hj hr]

/-- In the return parameter the inverse-permutation continuation agrees
with the signed reflected family on a dense open set. -/
theorem reflected_dense :
    ∃ O : Set (Fin B.length → ℂ), IsOpen O ∧ Dense O ∧
      ∀ s, (ref s) ∈ O → X.balancedOpposite Y s = regularReturn π w Y (ref s) := by
  have hj := isOpen_dense_regular Y.J (permutedParameter w) (permutedParameterCLM w)
    (fun _ => rfl) (permutedParameter_surjective w)
  have hr := isOpen_dense_regular Y.R (permutedParameter w) (permutedParameterCLM w)
    (fun _ => rfl) (permutedParameter_surjective w)
  have h := isOpen_dense_inter hj hr
  exact ⟨_, h.1, h.2, fun s hs => (X.balancedOpposite_eq Y hπ s).trans
    (chamberReturn_regular Y hs.1 hs.2)⟩

theorem reflected_on_line {d : Fin B.length → ℂ} (hd : Positive w d) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), X.balancedOpposite Y (parameter d z) =
      regularReturn π w Y (ref (parameter d z)) := by
  let d' := sp (ref d)
  have hd' : Positive w⁻¹ d' := (show Chamber w 0 d from hd).reflected
  have ht : Tendsto (fun z : ℂ => conj z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (map_ne_zero_iff _ (starRingEnd ℂ).injective).mpr hz
  filter_upwards [ht.eventually (Y.balancedDirect_on_line hd')] with z hz
  have he : parameter d' (conj z) = sp (ref (parameter d z)) := by
    funext i
    simp only [parameter, d', permutedParameter, map_mul, neg_mul]
  rw [he] at hz
  rw [X.balancedOpposite_eq Y hπ]
  unfold chamberReturn regularReturn
  rw [hz]

end Langlands.Endoscopy.GenericIntertwining.BlockLine.Operators
