import Langlands.Endoscopy.Weighted.UnramifiedRootScale
import Langlands.Endoscopy.Weighted.PairOffsetDescent

/-! # Galois transport after removal of the exceptional coroot factor -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable GeometricLie
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence GroupScheme.LocalSplitCell
open GroupScheme.LinkedRootParametrization GroupScheme.CocharacterUniformizer PinnedTransition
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

namespace LocalLevi

theorem unramified_torus_commute {x y : rationalPoints M₀} (hx : x ∈ T₀) (hy : y ∈ T₀) :
    Commute x y := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  let T := (CommGroupScheme.baseChange (algebraBaseMap F (L))).obj C.P.torus
  have hc (a b : Over.mk (𝟙 _) ⟶ T.X) : Commute a b := Commute.all _ _
  exact (hc s t).map (rationalPoints.map (j₀))

theorem unramified_torus_normalizes {x : rationalPoints M₀} (hx : x ∈ T₀) :
    IsNormalizingPoint (pin).inclusion (sectionOver Ω (towerPoint Ω C.M x))
      (Iso.refl (pin).torus) := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, ht⟩ := (overField Ω C.P.torus.toGrp).surjective (towerPoint Ω C.P.torus.toGrp s)
  rw [towerPoint_map, ← ht, ← overField_map, isNormalizingPoint_refl_iff,
    ← mem_torusCentralizer_base_iff]
  apply range_le_torusCentralizer (pin).inclusion _
  apply SubgroupFunctor.mem_range.mpr
  refine ⟨t, ?_⟩
  exact ((overField Ω C.M).symm_apply_apply _).symm

end LocalLevi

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

theorem normalPart_normalizes (τ : Gal(Ω/F))
    (W : C.DefectAction Z (towerPoint Ω C.M P.g) τ) :
    IsNormalizingPoint (pin).inclusion
      (sectionOver Ω (towerPoint Ω C.M (n₀ (τ.restrictNormal (L))))) W.iso := by
  have ht := LocalLevi.unramified_torus_normalizes
    (P.positionFactor_torus r N hu (τ.restrictNormal (L)))
  have hn := ht.inv.mul W.normalizes
  rw [Iso.refl_symm, Iso.trans_refl] at hn
  rw [normalPart, positionDefect, map_mul, map_inv, map_mul, map_inv,
    towerPoint_restrictNormal, sectionOver, map_mul, map_inv]
  exact hn

/-- The semilinear automorphism using the integral part of the defect. -/
def normalAct (σ : Δ) : MulAut (rationalPoints M₀) :=
  MulAut.conj (n₀ σ) * α σ

theorem normalAct_apply (σ : Δ) (x : rationalPoints M₀) : P.normalAct r N hu σ x =
    n₀ σ * α σ x * (n₀ σ)⁻¹ := rfl

theorem normalAct_torus (σ : Δ) {t : rationalPoints M₀} (ht : t ∈ T₀) :
    P.normalAct r N hu σ t = P.act σ t := by
  have hc := LocalLevi.unramified_torus_commute (P.act_mem σ ht)
    (P.positionFactor_torus r N hu σ)
  rw [normalAct_apply, normalPart, mul_inv_rev, inv_inv, mul_assoc _ (positionDefect P.g σ),
    mul_assoc, ← mul_assoc (positionDefect P.g σ * α σ t), ← act_apply, hc.eq, inv_mul_cancel_left]

theorem normalAct_integral (σ : Δ) (x : rationalPoints M₀) :
    P.normalAct r N hu σ x ∈ K₀ ↔ x ∈ K₀ := by
  have hn := P.normalPart_mem r N hu σ
  rw [normalAct_apply, Subgroup.mul_mem_cancel_right _ (inv_mem hn),
    Subgroup.mul_mem_cancel_left _ hn,
    A.levi.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff]

theorem normalAct_upper (h : C.Integral) (σ : Δ) :
    ∃ c : (L)ˣ, ν (c.val : Ω) = 0 ∧ ∀ s : L,
      P.normalAct r N hu σ (u₊ s) = if σ (P.rootUnit hu).val = (P.rootUnit hu).val
        then u₊ (c.val * σ s) else u₋ (c.val * σ s) := by
  obtain ⟨τ, he⟩ := AlgEquiv.restrictNormalHom_surjective Ω σ
  change τ.restrictNormal (L) = σ at he
  subst σ
  obtain ⟨W⟩ := P.diag.defectAction P.regular τ
  have hw := P.normalPart_normalizes r N hu τ W
  have hn := P.normalPart_mem r N hu (τ.restrictNormal (L))
  have hj := W.exceptional_image P.coordinates P.exceptional
  have hs : τ.restrictNormal (L) (P.rootUnit hu).val = (P.rootUnit hu).val ↔
      τ (P.z.value P.a : Ω) = (P.z.value P.a : Ω) := by
    rw [← (L).val.injective.eq_iff]
    have hc := τ.restrictNormal_commutes (L) (P.rootUnit hu).val
    exact ⟨fun h => hc.symm.trans h, fun h => hc.trans h⟩
  by_cases hf : τ (P.z.value P.a : Ω) = (P.z.value P.a : Ω)
  · rw [ite_eq_left hf] at hj
    simp only [ite_eq_left (hs.mpr hf)]
    exact (A.upperChart r N).transport (A.upperChart r N) W h P.z hn hw hj
  · rw [ite_eq_right hf] at hj
    simp only [ite_eq_right (mt hs.mp hf)]
    exact (A.upperChart r N).transport (A.lowerChart r N) W h P.z hn hw hj

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
