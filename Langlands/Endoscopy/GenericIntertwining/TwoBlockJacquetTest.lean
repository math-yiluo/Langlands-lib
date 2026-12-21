import Langlands.Endoscopy.GenericIntertwining.BlockJacquet
import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonProof

/-! # The Jacquet family on a section supported in the open cell -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining MeasureTheory HarmonicAnalysis Whittaker

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

local instance : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {N : ℕ} {B : BlockShape N}
variable [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  {μ : Measure F.Carrier} [μ.IsAddHaarMeasure]

namespace JacquetFamily

variable {π : Blocks.{u,v} F.canonicalTopologicalData B}
  {ψ : UnitaryAdditiveCharacter F.Carrier}
  {ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)}
  {Ω : ∀ s, functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
    ((standard F B).ind (leviAction F B π s))}

open BlockLine

set_option maxHeartbeats 1000000 in
open Classical in
/-- On a section whose values on `long⁻¹ N_c` are `w` on `N₀` and zero elsewhere, the
Jacquet family takes the value `vol(N₀) ω(w)`, at every parameter. -/
theorem eval_test (h : JacquetFamily F B π ψ μ ω Ω) (s : Fin B.length → ℂ)
    (f₀ : (standard F B).sections (leviAction F B π s))
    {N₀ : Set (jacquetCell F B μ).domain}
    (hN₀K : ∀ n ∈ N₀, (long F B)⁻¹ * (n : GeneralLinear N F.Carrier) ∈
      maximalCompact F.canonicalTopologicalData N)
    (hN₀χ : ∀ n ∈ N₀,
      entrywiseCharacter ψ.complex N (Subgroup.inclusion (jacquetCell F B μ).le n) = 1)
    (w : BlockTensor F.canonicalTopologicalData B π)
    (h0 : ∀ n : (jacquetCell F B μ).domain,
      (standard F B).eval (leviAction F B π s) f₀ ((long F B)⁻¹ * n) =
        if n ∈ N₀ then w else 0)
    (hmeas : MeasurableSet N₀) (hfin : (jacquetCell F B μ).μ N₀ ≠ ⊤) :
    (Ω s).val f₀ = ((jacquetCell F B μ).μ.real N₀ : ℂ) * ω w := by
  let d : Fin B.length → ℂ := fun i => -(i.val : ℂ)
  have hd : StrictAnti (fun i => (d i).re) := by
    intro i j hij
    simp only [d, Complex.neg_re, Complex.natCast_re, neg_lt_neg_iff]
    exact_mod_cast (show i.val < j.val from hij)
  obtain ⟨A, ha, -⟩ := h.continues s d hd
  have he : s + parameter d 0 = s := by
    ext i
    simp [parameter]
  suffices key : ∀ f₀ : (standard F B).sections (leviAction F B π (s + parameter d 0)),
      (∀ n : (jacquetCell F B μ).domain,
        (standard F B).eval (leviAction F B π (s + parameter d 0)) f₀ ((long F B)⁻¹ * n) =
          if n ∈ N₀ then w else 0) →
      (Ω (s + parameter d 0)).val f₀ = ((jacquetCell F B μ).μ.real N₀ : ℂ) * ω w by
    rw [he] at key
    exact key f₀ h0
  intro f₀ h0
  obtain ⟨f, hf, rfl⟩ := ha.lifts f₀
  refine ha.eval_zero hf (b := fun _ => ((jacquetCell F B μ).μ.real N₀ : ℂ) * ω w)
    analyticOnNhd_const (fun z _ => ?_)
  have hi := OpenCell.hasIntegral hf ha.iwasawa hN₀K hN₀χ w h0 hmeas hfin ω z
  rwa [Complex.real_smul] at hi

end JacquetFamily

end Langlands.Endoscopy.GenericIntertwining.BlockModels
