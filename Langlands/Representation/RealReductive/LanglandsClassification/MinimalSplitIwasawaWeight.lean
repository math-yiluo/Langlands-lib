import Langlands.Representation.RealReductive.LanglandsClassification.MinimalIwasawaCoordinates
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRefinementSplit
import Langlands.Representation.RealReductive.LanglandsClassification.SphericalXiMixedWeight
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.InductionUnitarity

/-! # The spherical weight of a minimal parabolic pair -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

universe u v

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean
open private nilpotentAd from Langlands.Representation.RealReductive.SphericalFunction
open private adOp_mapsTo_nilradical leviNilradicalTrace_split nilradical_le_lieAlgebra from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

variable (hP : P.IsMinimal)

local notation "d" => P.minimalIwasawaCoordinates hP
local notation "K" => R.maximalCompact
local notation "dk" => HarishChandraSchwartz.normalizedHaar K

private def iwasawaNilradicalEquiv : R.iwasawaNilpotentSpace P.regularLie ≃ₗ[ℝ] P.nilradical where
  toFun Y := ⟨Y.val, P.iwasawaNilpotentSpace_le_nilradical ⟨Y.val, Y.property, rfl⟩⟩
  invFun Y := ⟨⟨Y, nilradical_le_lieAlgebra P Y.property⟩, by
    rw [← P.nilradical_comap_eq_iwasawaNilpotentSpace]
    exact Y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem minimalIwasawaCoordinates_rho (H : (d).split) :
    (d).rho H = P.rho ⟨((H : R.lieAlgebra) : 𝔸), H.property⟩ := by
  let X : P.splitPart := ⟨((H : R.lieAlgebra) : 𝔸), H.property⟩
  let f : Module.End ℝ (R.iwasawaNilpotentSpace P.regularLie) := nilpotentAd d H
  have hf : P.iwasawaNilradicalEquiv.conj f =
      (adOp (X : 𝔸)).restrict (adOp_mapsTo_nilradical P (P.splitLeviInclusion X)) := by
    ext1 Y
    rfl
  change (2 : ℝ)⁻¹ * LinearMap.trace ℝ _ f = P.rho X
  rw [← LinearMap.trace_conj' f P.iwasawaNilradicalEquiv, hf]
  change (2 : ℝ)⁻¹ * P.leviNilradicalTrace (P.splitLeviInclusion X) = P.rho X
  rw [leviNilradicalTrace_split]
  ring

/-- Inverting changes the sign of the split coordinate when passing from `ANK`
 to the compact-inducing order. -/
theorem inductionSplitCoord_inv_eq_neg_projection (g : G) :
    P.inductionSplitCoord g⁻¹ = -⟨((((d).projection g : (d).split) : R.lieAlgebra) : 𝔸),
      ((d).projection g).property⟩ := by
  let p := (d).homeomorph.symm g
  let X : P.splitPart := ⟨((p.1 : R.lieAlgebra) : 𝔸), p.1.property⟩
  let Y : R.lieAlgebra := p.2.1
  let k := p.2.2
  have hY : (Y : 𝔸) ∈ P.nilradical := P.iwasawaNilpotentSpace_le_nilradical ⟨Y, p.2.1.property, rfl⟩
  let z := P.splitPartExp (-X)
  let a : P.inducingSubgroup := ⟨(z : G), P.leviSubgroup_le_inducingSubgroup z.property⟩
  have hn : R.exp (-Y) ∈ P.nilradicalSubgroup := P.exp_mem_nilradicalSubgroup (P.nilradical.neg_mem hY)
  let n : P.inducingSubgroup := ⟨R.exp (-Y), P.nilradicalSubgroup_le_inducingSubgroup hn⟩
  have hL : P.inducingLevi a = z := Subtype.ext (P.inducingLevi_eq z.property
    P.nilradicalSubgroup.one_mem (mul_one _))
  have hnL : P.inducingLevi n = 1 := Subtype.ext (P.inducingLevi_eq P.leviSubgroup.one_mem
    hn (one_mul _))
  have hg : R.exp (p.1 : R.lieAlgebra) * R.exp Y * (k : G) = g := by
    have he := (d).homeomorph.apply_symm_apply g
    rw [(d).homeomorph_eq_iwasawaMap] at he
    exact he
  have hga : ((k⁻¹ : R.maximalCompact) : G) * (n : G) * (a : G) = g⁻¹ := by
    change (k : G)⁻¹ * R.exp (-Y) * (P.splitPartExp (-X) : G) = g⁻¹
    rw [P.coe_splitPartExp, show (⟨(-X : P.splitPart), P.splitPart_le (-X).property⟩ :
      R.lieAlgebra) = -(p.1 : R.lieAlgebra) from rfl, R.exp_neg, R.exp_neg, ← hg]
    group
  change P.inductionSplitCoord g⁻¹ = -X
  rw [← hga, P.inductionSplitCoord_mul_inducing, P.inductionSplitCoord_compact_mul_inducing,
    hnL, P.splitCoord_one, zero_add, hL, P.splitCoord_splitPartExp]

theorem iwasawaWeight_minimalIwasawaCoordinates_inv (g : G) :
    (d).iwasawaWeight g⁻¹ = Real.exp (-P.rho (P.inductionSplitCoord g)) := by
  rw [RealReductiveGroup.IwasawaCoordinates.iwasawaWeight, P.minimalIwasawaCoordinates_rho hP]
  have he : (⟨(((d).projection g⁻¹ : R.lieAlgebra) : 𝔸), ((d).projection g⁻¹).property⟩ :
      P.splitPart) = -P.inductionSplitCoord g := by
    simpa only [inv_inv, neg_neg] using
      (congrArg Neg.neg (P.inductionSplitCoord_inv_eq_neg_projection hP g⁻¹)).symm
  rw [he, map_neg]

local instance : MeasurableSpace K := borel K
local instance : BorelSpace K := ⟨rfl⟩
local instance : CompactSpace K := R.compactSpace_maximalCompact

/-- In compact-inducing coordinates the mixed spherical coefficient is the
 compact integral of the two weights with exponent `-ρ`. -/
theorem sphericalXi_mul_inv_eq_integral_splitWeights (x y : G) :
    RealReductiveGroup.sphericalXi d (x * y⁻¹) =
      ∫ k : K, Real.exp (-P.rho (P.inductionSplitCoord (x * (k : G)))) *
        Real.exp (-P.rho (P.inductionSplitCoord (y * (k : G)))) ∂dk := by
  let : (dk).IsInvInvariant := R.isInvInvariant_maximalCompactHaar
  rw [(d).sphericalXi_mul_inv_eq_integral_iwasawaWeights]
  rw [← integral_inv_eq_self (fun k : K => (d).iwasawaWeight ((k : G) * x⁻¹) *
    (d).iwasawaWeight ((k : G) * y⁻¹)) dk]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun k => by
    change (d).iwasawaWeight ((↑(k⁻¹) : G) * x⁻¹) * (d).iwasawaWeight ((↑(k⁻¹) : G) * y⁻¹) = _
    rw [Subgroup.coe_inv, ← mul_inv_rev, ← mul_inv_rev,
      P.iwasawaWeight_minimalIwasawaCoordinates_inv hP, P.iwasawaWeight_minimalIwasawaCoordinates_inv hP]

end Langlands.RealReductive.ParabolicPair
