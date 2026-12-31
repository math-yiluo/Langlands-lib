import Langlands.Endoscopy.Weighted.FacetSpecialCovering
import Langlands.Endoscopy.Weighted.FacetOppositeFactorFixerProof

/-! # Iwasawa covering at a special chart position -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped ValuativeRel CategoryTheory.MonObj Pointwise

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 150000

/-- The opposite root factor criterion supplies the Iwasawa covering for the
integral points of any special base model of the chart. -/
theorem specialCovering_of_oppositeFactorFixer (hf : OppositeFactorFixerStatement.{i,x,y,r,u}) :
    SpecialCoveringStatement.{i,x,y,r,u} := by
  intro D I R S k _ _ F _ _ _ _ A B P W t v N hp hr hv C M h j ht hw hm b Q p l hQ hl hj
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  obtain ⟨H, hH, a, ha, hs, hn⟩ := b.special
  have := ha.isSplitSubtorus.mono
  obtain ⟨χ, hχ⟩ := (parabolicDynamic F C.G C.redG Q p hQ.isClosedSubgroup).mp hQ
  obtain ⟨ψ, hψ, he⟩ := hl.exists_centralCocharacter_of_dynamicParabolic C.redG χ
    ⟨hQ.isClosedSubgroup.mono_overHom, hχ⟩
  rw [hj] at he
  obtain ⟨w, hw'⟩ := M.inApartment_of_isCentral hψ
  obtain ⟨f, hf'⟩ := ha.exists_factor_of_commute isSplitTorus_gm (ψ ≫ j)
    ((hm.inApartment_comp hw').commute_special ha hs)
  let ξ : cocharacterLattice H := Additive.ofMul f
  obtain ⟨ν, hν, hsupport⟩ := ha.isSplitSubtorus.1.exists_genericCocharacter_refining a ξ
  have hB : standardParabolicPoints a ν ∅ ≤ (rationalPoints.map p).range := by
    have hle := (relativeRootSignInclusions F C.G C.redG H a ha ν ξ).1.mpr hsupport
    rw [show CommGroupScheme.groupHom ξ ≫ a = ψ ≫ j from hf', ← he.2] at hle
    rw [standardParabolicPoints, standardParabolic_empty_eq_dynamic_of_generic a ν C.redG ha hν]
    intro y hy
    exact SubgroupFunctor.mem_range.mp (hle _ hy)
  have hK : ∀ α ∈ relativeRoots a, ∀ z ∈ rootGroupPoints a α, z ∉ b.model.integralPoints →
      ∀ q, RelativeRoot.IsOppositeFactorPair a α z q → q.2 ∈ b.model.integralPoints := by
    intro α hα z hz hout q hq
    exact (b.points _).2 (hf hp hr hw ht hv ha hs α hα z hz (mt (b.points z).2 hout) q hq)
  obtain ⟨hN, hZ⟩ := normalizerPointsInfiniteField F C.G C.redG H a ha.isSplitSubtorus
  refine Set.eq_univ_of_forall fun g => ?_
  obtain ⟨y, hy, n, c, hc, rfl⟩ := exists_parabolic_normalizer_of_oppositeFactor C.redG ha hν hK g
  obtain ⟨d, -, hd, hconj⟩ := hn (n : rationalPoints C.G)⁻¹
    ((SetLike.ext_iff.mp hN _).mp ((normalizerPoints a).inv_mem n.2))
  have hz : (n : rationalPoints C.G) * d ∈ centralizerPoints a := by
    rw [hZ, Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨s, hs'⟩ := SubgroupFunctor.mem_range.mp hx
    have e := hconj s
    rw [show rationalPoints.map a s = x from hs', inv_inv] at e
    calc x * ((n : rationalPoints C.G) * d)
        = (n : rationalPoints C.G) *
          ((n : rationalPoints C.G)⁻¹ * x * (n : rationalPoints C.G)) * d := by group
      _ = (n : rationalPoints C.G) * (d * x * d⁻¹) * d := by rw [e]
      _ = (n : rationalPoints C.G) * d * x := by group
  have hprod := (rationalPoints.map p).range.mul_mem (hB hy)
    (hB (centralizerPoints_le_standardParabolicPoints a ν ∅ hz))
  exact Set.mem_mul.mpr ⟨y * ((n : rationalPoints C.G) * d), hprod, d⁻¹ * c,
    b.model.integralPoints.mul_mem (b.model.integralPoints.inv_mem ((b.points _).2 hd)) hc,
    by group⟩

/-- The rational parabolic and the full fixer of the specified special
position cover the group of rational points. -/
theorem specialCovering : SpecialCoveringStatement.{i,x,y,r,u} :=
  specialCovering_of_oppositeFactorFixer oppositeFactorFixer

end Langlands.Endoscopy.Weighted.Facet
