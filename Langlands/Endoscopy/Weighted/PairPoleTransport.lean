import Langlands.Endoscopy.Weighted.PairPoleStrata
import Langlands.Endoscopy.Weighted.PairNormalTransport

/-! # Galois transport of the simple-pole representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence GroupScheme.LocalSplitCell
open GroupScheme.LinkedRootParametrization GroupScheme.CocharacterUniformizer PinnedTransition
open SimultaneousTransfer StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {C : LocalLevi π ρ S}
local notation "Ω" => SeparableClosure F
local notation "L" => inertiaFixedField F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
local notation "M₁" => baseChanged F (SeparableClosure F) C.M
local notation "pin" => C.P.toSplitPinning

local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))

local notation "α" => rationalConjugate F (inertiaFixedField F) C.M

local notation "G₀" => rationalPoints (M₀)
namespace LocalLevi.DefectAction

variable {Z : ToralPoint D (SeparableClosure F)} {m : Points (SeparableClosure F) C.M}
    {τ : Gal(SeparableClosure F/F)} (W : C.DefectAction Z m τ)

theorem opposite_image (a : (pin).rootIndex) :
    C.correctedPermutation τ W.weyl ((pin).rootDatum.reflectionPerm a a) =
      (pin).rootDatum.reflectionPerm (C.correctedPermutation τ W.weyl a)
        (C.correctedPermutation τ W.weyl a) := by
  apply (pin).rootDatum.root.injective
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
    ← W.root_weight, ← W.root_weight, RootPairing.root_reflectionPerm,
    RootPairing.reflection_apply_self, ← W.weight, ← W.weight, map_neg, map_neg]

end LocalLevi.DefectAction

namespace LocalLieFamily.PairPositions
open RationalLie
open scoped Classical
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
    {b : RegularParameter π ρ S} {i : D.I} {Z : ToralPoint D (SeparableClosure F)}
    {A : C.ToralModel} (P : U.PairPositions A b Z i)
    (r : KostantRootMaps C.P.toSplitPinning (fun _ => 1))
    (N : KostantRootMaps.RootLift C.P.toSplitPinning A.fixedIntegral P.a)
    (hu : ∀ x, Z x ∈ inertiaFixedField F)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)

local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
local notation "n₀" => P.normalPart r N hu
local notation "u₊" => A.unramifiedUpper r N
local notation "u₋" => A.unramifiedLower r N

theorem normalAct_lower (h : C.Integral) (σ : Δ) :
    ∃ c : (L)ˣ, ν (c.val : Ω) = 0 ∧ ∀ s : L,
      P.normalAct r N hu σ (u₋ s) = if σ (P.rootUnit hu).val = (P.rootUnit hu).val
        then u₋ (c.val * σ s) else u₊ (c.val * σ s) := by
  obtain ⟨τ, he⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  change τ.restrictNormal (L) = σ at he
  subst σ
  obtain ⟨W⟩ := P.diag.defectAction P.regular τ
  have hw := P.normalPart_normalizes r N hu τ W
  have hn := P.normalPart_mem r N hu (τ.restrictNormal (L))
  have hj := W.exceptional_image P.coordinates P.exceptional
  have hl := W.opposite_image P.a
  have hs : τ.restrictNormal (L) (P.rootUnit hu).val = (P.rootUnit hu).val ↔
      τ (P.z.value P.a : Ω) = (P.z.value P.a : Ω) := by
    rw [← (L).val.injective.eq_iff]
    have hc := τ.restrictNormal_commutes (L) (P.rootUnit hu).val
    exact ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
  by_cases hf : τ (P.z.value P.a : Ω) = (P.z.value P.a : Ω)
  · rw [ite_eq_left hf] at hj
    rw [hj] at hl
    simp only [ite_eq_left (hs.mpr hf)]
    exact (A.lowerChart r N).transport (A.lowerChart r N) W h P.z hn hw hl
  · rw [ite_eq_right hf] at hj
    rw [hj] at hl
    have heq : (pin).rootDatum.reflectionPerm ((pin).rootDatum.reflectionPerm P.a P.a)
        ((pin).rootDatum.reflectionPerm P.a P.a) = P.a := by
      apply (pin).rootDatum.root.injective
      rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
        RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
    rw [heq] at hl
    simp only [ite_eq_right (mt hs.mp hf)]
    exact (A.lowerChart r N).transport (A.upperChart r N) W h P.z hn hw hl

theorem rootUnit_ord (hv : ν (Z (D.datum.root i)) = 1) :
    ν ((P.rootUnit hu).val : Ω) = 1 := by
  change ν (P.z.value P.a : Ω) = _
  rcases P.exceptional.value with h | h
  · rwa [h]
  · rwa [h, AddValuation.map_neg]

namespace PoleParameter

def transport (s : PoleParameter F) (σ : Δ) (c : (L)ˣ) (hc : ν (c.val : Ω) = 0) :
    PoleParameter F where
  unit := Units.mk0 (c.val * σ s.unit.val)
    (mul_ne_zero c.ne_zero ((map_ne_zero σ).mpr s.unit.ne_zero))
  ord := by
    change ν ((c.val * σ s.unit.val : L) : Ω) = _
    obtain ⟨τ, he⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
    change τ.restrictNormal (L) = σ at he
    have hτ : (τ.restrictNormal (L) s.unit.val : Ω) = τ (s.unit.val : Ω) :=
      τ.restrictNormal_commutes (L) s.unit.val
    rw [IntermediateField.coe_mul, AddValuation.map_mul, hc, zero_add, ← he, hτ,
      LocalField.algebraicExtensionAddValuation_invariant, s.ord]

end PoleParameter

private theorem split_translation {G : Type*} [Group G] (d g f a x : G) :
    d * (a * x) = (d * g⁻¹ * (g * a * g⁻¹) * (f * ((f⁻¹ * g) * x * (f⁻¹ * g)⁻¹))) *
      (f⁻¹ * g) := by group

namespace PoleCoordinates
variable {P} (D₀ : P.PoleCoordinates)
local notation "d₀" => A.unramifiedCoroot D₀.maps D₀.lift
local notation "f₀" => P.positionFactor D₀.maps D₀.lift hu
local notation "β" => P.normalAct D₀.maps D₀.lift hu

/-- Returning to the lower root leaves only an integral diagonal factor. -/
theorem transport_lower (hv : ν (Z (D.datum.root i)) = 1) (σ : Δ) (s : PoleParameter F) :
    ∃ t : PoleParameter F, ∃ u : (L)ˣ, ν (u.val : Ω) = 0 ∧
      (f₀ σ * β σ (D₀.lower s))⁻¹ * (d₀ u * D₀.lower t) ∈ K₀ := by
  obtain ⟨c, hc, h⟩ := P.normalAct_lower D₀.maps D₀.lift hu D₀.integral σ
  let t := s.transport σ c hc
  rw [lower, h, positionFactor]
  by_cases hf : σ (P.rootUnit hu).val = (P.rootUnit hu).val
  · refine ⟨t, 1, ?_, ?_⟩
    · rw [Units.val_one, IntermediateField.coe_one, AddValuation.map_one]
    rw [ite_eq_left hf, ite_eq_left hf, map_one]
    change (1 * D₀.lower t)⁻¹ * (1 * D₀.lower t) ∈ K₀
    rw [inv_mul_cancel]; exact (K₀).one_mem
  · refine ⟨t, P.rootUnit hu * t.unit, ?_, ?_⟩
    · rw [Units.val_mul, IntermediateField.coe_mul, AddValuation.map_mul, P.rootUnit_ord hu hv,
        t.ord, ← WithTop.coe_one, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]
    rw [ite_eq_right hf, ite_eq_right hf, map_mul]
    exact D₀.upper_lower (d₀ (P.rootUnit hu)) t

theorem translate_iff (c : LeviClasses (U.y b)) (σ : Δ) (a x w : G₀) :
    w⁻¹ * positionDefect (P.change c) σ * α σ (a * x) ∈ K₀ ↔
      w⁻¹ * (P.offset c σ * P.act σ a * (f₀ σ * β σ x)) ∈ K₀ := by
  rw [mul_assoc, map_mul, split_translation (positionDefect (P.change c) σ)
    (positionDefect P.g σ) (f₀ σ), ← mul_assoc w⁻¹]
  exact (K₀).mul_mem_cancel_right (P.normalPart_mem D₀.maps D₀.lift hu σ)

theorem translate_torus_iff (c : LeviClasses (U.y b)) (σ : Δ) (a w : G₀) :
    w⁻¹ * positionDefect (P.change c) σ * α σ a ∈ K₀ ↔
      w⁻¹ * (P.offset c σ * P.act σ a * f₀ σ) ∈ K₀ := by
  simpa only [map_one, mul_one] using D₀.translate_iff hu c σ a 1 w

include hu in
theorem translate_lower_iff (hv : ν (Z (D.datum.root i)) = 1)
    (c : LeviClasses (U.y b)) (σ : Δ) (a : G₀) (s : PoleParameter F) :
    ∃ t : PoleParameter F, ∃ u : (L)ˣ, ν (u.val : Ω) = 0 ∧ ∀ w : G₀,
      w⁻¹ * positionDefect (P.change c) σ * α σ (a * D₀.lower s) ∈ K₀ ↔
      w⁻¹ * (P.offset c σ * P.act σ a * d₀ u * D₀.lower t) ∈ K₀ := by
  obtain ⟨t, u, h, hk⟩ := D₀.transport_lower hu hv σ s
  refine ⟨t, u, h, fun w => ?_⟩
  rw [D₀.translate_iff hu, mul_assoc (P.offset c σ * P.act σ a) (d₀ u)]
  have he := coset_mul_left (P.offset c σ * P.act σ a) hk
  exact ⟨fun hw => coset_trans hw he, fun hw => coset_trans hw (coset_symm he)⟩

include hu in
/-- At a simple pole, fixedness forces integral torus displacement for the offset alone. -/
theorem integral_of_lower (hv : ν (Z (D.datum.root i)) = 1)
    (c : LeviClasses (U.y b)) (σ : Δ) {a : G₀} (ha : a ∈ T₀) (s : PoleParameter F)
    (hk : (a * D₀.lower s)⁻¹ * positionDefect (P.change c) σ * α σ (a * D₀.lower s) ∈ K₀) :
    a⁻¹ * (P.offset c σ * P.act σ a) ∈ K₀ := by
  obtain ⟨t, u, h, he⟩ := D₀.translate_lower_iff hu hv c σ a s
  have hb := (T₀).mul_mem ((T₀).mul_mem (P.offset_mem c σ) (P.act_mem σ ha))
    (A.unramifiedDiag_torus D₀.maps D₀.lift u)
  have hp := D₀.lower_projection ha hb s t ((he _).mp hk)
  rw [← mul_assoc, Subgroup.mul_mem_cancel_right _ (A.unramifiedDiag_integral
    D₀.maps D₀.lift u h)] at hp
  exact hp

end PoleCoordinates
end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
