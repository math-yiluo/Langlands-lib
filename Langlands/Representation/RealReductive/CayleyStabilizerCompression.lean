import Langlands.Representation.RealReductive.CayleyComponentGeneration

/-! # Vanishing of component compressions outside a parameter stabilizer bound -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean ContinuousLinearMap
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w i k l
set_option maxHeartbeats 2200000
namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G] {H V : Subgroup G} [H.Normal] [V.Normal]
  {K : Type l} [Group K] [TopologicalSpace K]
  {σ : HilbertRepresentation.{v,w} G} {τ : HilbertRepresentation.{l,i} K}
  {ρ : HilbertRepresentation.{v,k} H}

/-- Orthogonality to all translates outside the specified subgroup. -/
def HasOrthogonalTranslates (σ : HilbertRepresentation.{v,w} G) (V : Subgroup G)
    {E : Type i} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (j : E →ₗᵢ[ℂ] σ.Space) : Prop :=
  ∀ g ∉ V, ∀ x y, ⟪j x, σ.action g (j y)⟫_ℂ = 0

/-- Disjointness on a smaller normal subgroup forces vanishing of the compression
for any intermediate irreducible constituent, even if its range is not invariant under `V`. -/
theorem hasOrthogonalTranslates_of_disjoint (f : K →* G) (p : H →* K)
    (hf : ∀ v, f v ∈ V) (hp : ∀ h, f (p h) = h)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (ht : τ.IsIrreducible) (hr : ρ.IsIrreducible)
    (hd : HasNoIntertwinersOutside V ρ.action)
    (j : τ.Space →ₗᵢ[ℂ] σ.Space) (b : ρ.Space →ₗᵢ[ℂ] σ.Space)
    (hj : ∀ v z, j (τ.action v z) = σ.action (f v) (j z))
    (hb : ∀ (h : H) z, b (ρ.action h z) = σ.action h (b z)) :
    σ.HasOrthogonalTranslates V j := by
  let D := j.toContinuousLinearMap.adjoint
  have ht' : τ.IsUnitary := by
    intro v z y
    rw [← j.inner_map_map,hj,hj,hu,j.inner_map_map]
  have hr' : ρ.IsUnitary := by
    intro v z y
    rw [← b.inner_map_map,hb,hb,hu,b.inner_map_map]
  have hD : ∀ v z, D (σ.action (f v) z) = τ.action v (D z) :=
    adjoint_mem_boundedIntertwiners τ.action (σ.action.comp f) ht' (fun v => hu (f v))
      ⟨j.toContinuousLinearMap,hj⟩
  have hconj (g : G) (h : H) (z : σ.Space) :
      D (σ.action g (σ.action h z)) = τ.action (p (MulAut.conjNormal g h)) (D (σ.action g z)) := by
    rw [← hD, hp, ← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    change D (σ.action (g * (h : G)) z) = D (σ.action (g * (h : G) * g⁻¹ * g) z)
    rw [inv_mul_cancel_right]
  intro g hg y z
  let T := D.comp ((σ.action g).comp j.toContinuousLinearMap)
  suffices hT : T = 0 by
    change ⟪j.toContinuousLinearMap y, _⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact (congrArg (fun w => ⟪y,w⟫_ℂ) (show D (σ.action g (j z)) = 0 from
      DFunLike.congr_fun hT z)).trans (inner_zero_right _)
  by_contra hT
  have hb₀ : b.toContinuousLinearMap ≠ 0 := by
    let := hr.1
    obtain ⟨w,hw⟩ := exists_ne (0 : ρ.Space)
    exact fun h => hw (b.injective ((DFunLike.congr_fun h w).trans (map_zero b).symm))
  have hTD : T.comp D ≠ 0 := by
    intro h
    apply hT
    ext1 w
    have e : D (j w) = w := DFunLike.congr_fun j.adjoint_comp_self w
    exact (congrArg T e.symm).trans (DFunLike.congr_fun h (j w))
  obtain ⟨x,hx⟩ := exists_nonzero_translated_composite hi b.toContinuousLinearMap (T.comp D) hb₀ hTD
  let B := D.comp ((σ.action x).comp b.toContinuousLinearMap)
  have hB : B ≠ 0 := by
    intro h
    apply hx
    ext1 w
    change T (B w) = 0
    rw [h,zero_apply,map_zero]
  have hB' : B.adjoint ≠ 0 := fun h => hB (by simpa using congrArg ContinuousLinearMap.adjoint h)
  obtain ⟨v,hv⟩ := exists_nonzero_translated_composite ht (T.comp B) B.adjoint hx hB'
  let a := x⁻¹ * (f v * g) * x
  have ha : a ∉ V := by
    intro h
    have h' : f v * g ∈ V := by
      simpa only [a,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,mul_one] using
        (inferInstance : V.Normal).conj_mem _ h x
    exact hg (by simpa using V.mul_mem (V.inv_mem (hf v)) h')
  let q := p.comp (MulAut.conjNormal x (H := H)).toMonoidHom
  have hq (h : H) (w : ρ.Space) : B (ρ.action h w) = τ.action (q h) (B w) := by
    change D (σ.action x (b (ρ.action h w))) = _
    rw [hb]
    exact hconj x h _
  have he : ∀ (h : H) w, B.adjoint (τ.action (q h) w) = ρ.action h (B.adjoint w) :=
    adjoint_mem_boundedIntertwiners ρ.action (τ.action.comp q) hr' (fun h => ht' (q h)) ⟨B,hq⟩
  apply hv
  apply hd a ha
  intro h w
  change B.adjoint (τ.action v (T (B (ρ.action h w)))) = ρ.action _ (B.adjoint (τ.action v (T (B w))))
  rw [hq, ← he]
  apply congrArg B.adjoint
  apply j.injective
  rw [hj,hj,hj]
  have hfq (t : H) : f (q t) = x * (t : G) * x⁻¹ := hp (MulAut.conjNormal x t)
  change σ.action (f v) (j (D (σ.action g (j (τ.action (q h) (B w)))))) = _
  rw [hj, hfq, show x * (h : G) * x⁻¹ = (MulAut.conjNormal x h : H).val from rfl,
    hconj, hj, hp, hfq, ← mul_apply_eq_comp (σ.action _) (σ.action _), ← map_mul σ.action,
    ← mul_apply_eq_comp (σ.action _) (σ.action _), ← map_mul σ.action]
  have heq : f v * (MulAut.conjNormal g (MulAut.conjNormal x h) : H).val =
      x * (MulAut.conjNormal a h : H).val * x⁻¹ * f v := by
    change f v * (g * (x * (h : G) * x⁻¹) * g⁻¹) = x * (a * (h : G) * a⁻¹) * x⁻¹ * f v
    unfold a
    group
  rw [heq]
  rfl
end HilbertRepresentation

namespace ParabolicPair
open RealReductiveGroup
attribute [local instance] connectedComponentNormal
open private componentInductionInclusion componentInductionCompression inclusion_equivariant
  inclusion_inner compression_vanish from Langlands.Representation.RealReductive.ParabolicCosetResolution
open private normalizedInductionIsometry from Langlands.Representation.RealReductive.InductionOrthogonalSum
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup}
  {U : Subgroup G} [U.Normal]
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "M" => P.zeroLeviSubgroup
local notation "D" => Subgroup.connectedComponentOfOne M
local notation "Q" => P.componentPair
local notation "V" => MonoidHom.ker (MonoidHom.comp (QuotientGroup.mk' U) P.zeroLeviSubgroup.subtype)

/-- Compact parameter stabilizers bound the support of the compression to
any constituent on the component zero Levi. -/
theorem HasComponentStabilizerBound.hasOrthogonalTranslates (hs : P.HasComponentStabilizerBound σ U)
    (hU : H ≤ U) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (ht : τ.IsIrreducible)
    (j : τ.Space →ₗᵢ[ℂ] σ.Space)
    (hj : ∀ t z, j (τ.action t z) = σ.action (P.componentZeroLeviInclusion t) (j z)) :
    σ.HasOrthogonalTranslates V j := by
  obtain ⟨ρ,hr,hd,b,hb⟩ := P.exists_disjoint_component_of_stabilizer σ hU hs
  let p : D →* (Q).zeroLeviSubgroup :=
    { toFun := fun t => ⟨⟨t.val,continuous_subtype_val.mapsTo_connectedComponent (1 : M) t.property⟩,
        (P.componentPair_zeroLevi _).mpr t.val.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  exact HilbertRepresentation.hasOrthogonalTranslates_of_disjoint P.componentZeroLeviInclusion p
    (fun v => (QuotientGroup.eq_one_iff _).mpr (hU v.val.property)) (fun _ => rfl)
    hi hu ht hr hd j b hj hb

/-- Orthogonality outside the stabilizer bound survives normalized induction. -/
theorem IsComponentConstituent.exists_orthogonalTranslates (ht : P.IsComponentConstituent σ τ)
    (ν : P.ComplexDual) (hI : R.IsInnerType) (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (hU : H ≤ U) (hs : P.HasComponentStabilizerBound σ U) :
    ∃ J : ((Q).normalizedInduction τ ν).Space →ₗᵢ[ℂ] (P.normalizedInduction σ ν).Space,
      (∀ (h : H) z, J (((Q).normalizedInduction τ ν).action h z) =
        (P.normalizedInduction σ ν).action h (J z)) ∧ (P.normalizedInduction σ ν).HasOrthogonalTranslates U J := by
  obtain ⟨j,hj⟩ := ht.2
  have horth := hs.hasOrthogonalTranslates hU hi hu ht.1 j hj
  let r := j.toContinuousLinearMap.adjoint
  have ht' : τ.IsUnitary := by
    intro v z y
    rw [← j.inner_map_map,hj,hj,hu,j.inner_map_map]
  have hr : ∀ t z, r ((P.componentCoefficient σ).action t z) = τ.action t (r z) :=
    adjoint_mem_boundedIntertwiners τ.action (P.componentCoefficient σ).action ht'
      (fun t => hu (P.componentZeroLeviInclusion t)) ⟨j.toContinuousLinearMap,hj⟩
  have hv (m : M) (hm : m ∉ V) (x : τ.Space) : r (σ.action m (j x)) = 0 := by
    apply ext_inner_left ℂ
    intro y
    change ⟪y,j.toContinuousLinearMap.adjoint _⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact horth m hm y x
  let J := normalizedInductionIsometry P.componentPair (σ := τ) (τ := P.componentCoefficient σ) ν j hj
  let e := P.componentInductionEquiv σ ν hI hu
  refine ⟨e.symm.toLinearIsometry.comp J,fun g x => ?_,fun g hg x y => ?_⟩
  · exact (inclusion_equivariant P σ ν hI hu τ j.toContinuousLinearMap hj g x).symm
  · let L := componentInductionInclusion P σ ν hI hu τ j.toContinuousLinearMap hj
    have ha (x y) : ⟪j.toContinuousLinearMap x,y⟫_ℂ = ⟪x,r y⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    change ⟪L x, (P.normalizedInduction σ ν).action g (L y)⟫_ℂ = 0
    refine (inclusion_inner P σ ν hI hu τ j.toContinuousLinearMap r hj hr ha x _).trans ?_
    rw [compression_vanish P σ ν hI hu τ j.toContinuousLinearMap r hj hr hU hv g
      (fun h => hg ((QuotientGroup.eq_one_iff _).mp h)),inner_zero_right]

end ParabolicPair
end Langlands.RealReductive
