import Langlands.Global.HermitianFrameLineQuotient
import Langlands.Global.SimilitudeMultiplierWeil

/-! # Similitude covolumes over rational division algebras -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical
open Langlands.QuotientIntegration Topology Set MeasureTheory.Measure
namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance (ρ : AlgebraInvolution ℚ B) : T2Space ρ.SlicePoints :=
  ρ.slicePoints_t2Space
private local instance (ρ : AlgebraInvolution ℚ B) : LocallyCompactSpace ρ.SlicePoints :=
  ρ.slicePoints_locallyCompactSpace
private local instance (ρ : AlgebraInvolution ℚ B) : SecondCountableTopology ρ.SlicePoints := by
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (ρ.Points ℝ) :=
    KottwitzLocal.points_secondCountableTopology ρ ℝ
  let : SecondCountableTopology ρ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (ρ.realSlice : Set (ρ.Points ℝ))
  let : SecondCountableTopology ρ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology ρ (FiniteAdeles ℚ)
  exact inferInstanceAs (SecondCountableTopology (ρ.realSlice × ρ.FiniteAdelicPoints))

private local instance (ρ : AlgebraInvolution ℚ B) : BorelSpace ρ.FiniteAdelicPoints := ⟨rfl⟩

/-- The hermitian level of a symmetric rational unit. -/
def frameUnitLevel (σ : AlgebraInvolution ℚ B) (u : Bˣ) (hu : σ (u : B) = u) : rationalLevels σ :=
  ⟨u, sub_eq_zero.mpr hu⟩

variable [IsSimpleRing B]

/-- The kernel quotient mass is the mass on the line domain for a product
whose finite factor satisfies the multiplier congruence identity. -/
theorem IsFrameAdjoint.exists_kernelLineMass
    (ht : IsFrameAdjoint σ (a:B) τ) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    {Q : Type*} [CommGroup Q] [TopologicalSpace Q] [MeasurableSpace Q] [BorelSpace Q]
    {p : τ.SlicePoints →* Q} {j : Q → ℝˣ × Afˣ} {δ : Measure Q} [T2Space Q] [δ.IsHaarMeasure]
    (hc : HasSliceMultiplierCoordinates τ p j)
    {ν : Measure τ.realSlice} {μ : Measure τ.FiniteAdelicPoints} {m : Measure τ.SlicePoints}
    (hm : τ.IsSliceProductHaar ν μ m) (hp : Continuous p) (ho : IsOpenMap p)
    (w : OpenImageKernelWeilData p τ.rationalSliceSubgroup m δ) :
    ∃ ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))),
      ρ.IsHaarMeasure ∧ HasFrameLineFactorization a ht μ ρ (frameMultiplierMass j δ) ∧
      w.rationalQuotientMeasure univ = frameLineProduct a ht ν ρ (frameLineDomain σ a) := by
  let := w.kernelHaar
  obtain ⟨ρ,hρ,he,hf⟩ := ht.exists_frameLineFactorization (a := a) hc hm hp ho w
  refine ⟨ρ,hρ,hf,?_⟩
  rw [ht.kernel_quotient_mass (a := a) hc hdiv w.rationalCompatible,
    IsFrameAdjoint.frameLineKernelMeasure, he]

end Langlands.Global.WeilSiegel

namespace Langlands.Global
open WeilSiegel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
attribute [local instance] multiplierMeasurableSpace multiplierBorelSpace

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
    (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind) (u : Bˣ) (hu : σ (u : B) = u)
local notation "τ" => σ.hermitianTwist u hu

include hσ in
/-- Trace compatibility implies equality of the similitude covolumes for a
rational division algebra with involution of the second kind. -/
theorem AreTraceCompatible.covolume_eq_of_division
    (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    {m : Measure σ.SlicePoints} {m' : Measure (τ).SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient (τ).rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ (τ) m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible (τ).rationalSliceSubgroup m' Measure.count ν') :
    ν univ = ν' univ := by
  obtain ⟨r,f,r',f',c,hm,hm',hd,hd',Λ,hΛ,hf⟩ := hm
  let := hm.haar
  let := hm'.haar
  let := hm.slice_haar
  let := hm'.slice_haar
  let := hm.finite_haar
  let := hm'.finite_haar
  let b := Module.finBasis ℚ B
  let δ : Measure (σ.sliceMultiplierQuotient hσ) := Measure.haar
  obtain ⟨ζ,_,w,w',he,he'⟩ := σ.sliceMultiplier_covolume_factorizations hσ b u hu hν hν' δ
  have hp := σ.hasOpenRationalImage_sliceMultiplierMap hσ b
  have hp' := σ.hasOpenRationalImage_twistSliceMultiplierMap hσ b u hu
  have hj := σ.hasSliceMultiplierCoordinates_sliceMultiplierMap b hσ
  have hj' := σ.hasSliceMultiplierCoordinates_twistSliceMultiplierMap b hσ u hu
  let a := frameUnitLevel σ u hu
  let a' := frameUnitLevel σ 1 (by exact σ.map_one)
  have ht : IsFrameAdjoint σ (a:B) (τ) := IsFrameAdjoint.twist σ u hu
  have ht' : IsFrameAdjoint σ (a':B) σ := IsFrameAdjoint.one σ
  obtain ⟨ρ,hρ,hs,hk⟩ := ht.exists_kernelLineMass (a := a) hdiv hj' hm' hp'.continuous hp'.isOpenMap w'
  obtain ⟨ρ',hρ',hs',hk'⟩ := ht'.exists_kernelLineMass (a := a') hdiv hj hm hp.continuous hp.isOpenMap w
  rw [he,he',hk,hk']
  exact congrArg (fun x : ℝ≥0∞ => x * ζ univ)
    (HasFrameLineFactorization.line_mass_eq hσ hΛ hdiv (a' := a') rfl hf hd' hd hs hs').symm

end Langlands.Global
