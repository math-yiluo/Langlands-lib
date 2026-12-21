import Langlands.Representation.RealReductive.ComponentCompactModel
import Langlands.Representation.RealReductive.HilbertCosetResolution

/-! # Coset resolutions through normalized parabolic induction -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Function
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace RealReductiveGroup.connectedComponentNormal
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (hI : R.IsInnerType) (hu : σ.IsUnitary)
  (τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup)
  {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
set_option maxHeartbeats 2000000
local notation "K" => R.maximalCompact
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "μ₀" => R.identityComponent.maximalCompactHaar
local notation "Q" => P.componentPair
local notation "σ₀" => P.componentCoefficient σ
local notation "π" => P.normalizedInduction σ ν
local notation "ρ" => ParabolicPair.normalizedInduction P.componentPair τ ν
local notation "e₀" => P.componentInductionEquiv σ ν hI hu
local notation "E₀" => P.componentCompactModel σ ν hI hu
local notation "p₀" => QuotientGroup.mk' U
local notation "p₁" => MonoidHom.comp (QuotientGroup.mk' U) P.zeroLeviSubgroup.subtype
local notation "m₀" => P.compactLeviToZeroLevi

/-- One coefficient space for the component parabolic, embedded as the
identity coset in a resolution of the full parabolic coefficient. The
additional compact Levi element has prescribed scalar on that space. -/
def HasComponentCosetModel (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)]
    (m : P.compactLevi) (b : ℂ) : Prop :=
  ∃ (s : G ⧸ U → P.compactLevi) (j : τ.Space →L[ℂ] σ.Space) (r : σ.Space →L[ℂ] τ.Space),
    σ.IsCosetResolution ((QuotientGroup.mk' U).comp P.zeroLeviSubgroup.subtype)
      (fun a => m₀ (s a)) j r ∧
    (∀ t x, j (τ.action t x) = (σ₀).action t (j x)) ∧
    (∀ t x, r ((σ₀).action t x) = τ.action t (r x)) ∧
    ∀ x, σ.action (m₀ m) (j x) = b • j x

include hI in
theorem exists_compactLevi_mul_component (g : G) :
    ∃ (m : P.compactLevi) (x : H), g = ((m : K) : G) * (x : G) := by
  obtain ⟨k,hk⟩ := R.compactQuotientMap_surjective (U := H) le_rfl (QuotientGroup.mk' H g)
  obtain ⟨a,m,hm,he⟩ := P.exists_identityCompact_mul_zeroLevi hI k
  have ha : QuotientGroup.mk' H (R.identityCompactInclusion a : G) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr a.val.property
  change QuotientGroup.mk' H (k : G) = _ at hk
  rw [← he,Subgroup.coe_mul,map_mul,ha,one_mul] at hk
  exact ⟨⟨m,hm⟩,⟨(m : G)⁻¹ * g,QuotientGroup.eq.mp hk⟩,(mul_inv_cancel_left _ _).symm⟩

section Maps
variable (j : τ.Space →L[ℂ] σ.Space) (r : σ.Space →L[ℂ] τ.Space)
  (hj : ∀ t x, j (τ.action t x) = (P.componentCoefficient σ).action t (j x))
  (hr : ∀ t x, r ((P.componentCoefficient σ).action t x) = τ.action t (r x))

private def componentInductionInclusion : (ρ).Space →L[ℂ] (π).Space :=
  (e₀).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((Q).normalizedInductionMap (σ := τ) (τ := σ₀) ν j hj)

private def componentInductionCompression : (π).Space →L[ℂ] (ρ).Space :=
  ((Q).normalizedInductionMap (σ := σ₀) (τ := τ) ν r hr).comp
    (e₀).toContinuousLinearEquiv.toContinuousLinearMap

local notation "J" => P.componentInductionInclusion σ ν hI hu τ j hj
local notation "D" => P.componentInductionCompression σ ν hI hu τ r hr
local notation "Lτ" => Lp τ.Space 2 μ₀

private theorem ae_inclusion (x : (ρ).Space) :
    E₀ (J x) =ᵐ[μ₀] fun k => j ((x : (Q).normalizedInductionSpace τ ν).val k) := by
  change (e₀ ((e₀).symm ((Q).normalizedInductionMap (σ := τ) (τ := σ₀) ν j hj x))).val =ᵐ[μ₀] _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Q).coeFn_normalizedInductionMap (σ := τ) (τ := σ₀) ν j hj x

private theorem ae_compression (x : (π).Space) :
    ((D x : (Q).normalizedInductionSpace τ ν).val : Lτ) =ᵐ[μ₀] fun k => r (E₀ x k) :=
  (Q).coeFn_normalizedInductionMap (σ := σ₀) (τ := τ) ν r hr (e₀ x)

private theorem inclusion_equivariant (g : H) (x : (ρ).Space) :
    (π).action (g : G) (J x) = J ((ρ).action g x) := by
  apply (e₀).injective
  change e₀ (P.normalizedInductionRep σ ν g ((e₀).symm _)) = e₀ ((e₀).symm _)
  rw [P.componentInductionEquiv_intertwines, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]
  exact ((Q).normalizedInductionMap_intertwines (σ := τ) (τ := σ₀) ν j hj g x).symm

private theorem compression_inclusion (hl : ∀ x, r (j x) = x) (x : (ρ).Space) : D (J x) = x := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [P.ae_compression σ ν hI hu τ r hr (J x),P.ae_inclusion σ ν hI hu τ j hj x]
    with k hk hk'
  exact hk.trans ((congrArg r hk').trans (hl _))

private theorem inclusion_inner (ha : ∀ x y, ⟪j x,y⟫_ℂ = ⟪x,r y⟫_ℂ)
    (x : (ρ).Space) (y : (π).Space) : ⟪J x,y⟫_ℂ = ⟪x,D y⟫_ℂ := by
  rw [← (e₀).inner_map_map]
  change ⟪E₀ (J x),E₀ y⟫_ℂ =
    ⟪(x : (Q).normalizedInductionSpace τ ν).val,(D y : (Q).normalizedInductionSpace τ ν).val⟫_ℂ
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.ae_inclusion σ ν hI hu τ j hj x,P.ae_compression σ ν hI hu τ r hr y]
    with k hk hk'
  rw [hk,hk',ha]

omit [Fintype (G ⧸ U)] in
private theorem compression_vanish (hU : H ≤ U)
    (hv : ∀ g, p₁ g ≠ 1 → ∀ x, r (σ.action g (j x)) = 0)
    (g : G) (hg : p₀ g ≠ 1) (x : (ρ).Space) : D ((π).action g (J x)) = 0 := by
  obtain ⟨m,t,rfl⟩ := P.exists_compactLevi_mul_component hI g
  have ht : p₀ (t : G) = 1 := (QuotientGroup.eq_one_iff _).mpr (hU t.property)
  rw [map_mul,ht,mul_one] at hg
  rw [map_mul,mul_apply_eq_comp,P.inclusion_equivariant σ ν hI hu τ j hj]
  let y := (ρ).action t x
  have ha := RealReductiveGroup.measurePreserving_identityComponentCompactConj (R := R) (m : K)⁻¹
  apply Subtype.ext
  change ((D ((π).action ((m : K) : G) (J y)) : (Q).normalizedInductionSpace τ ν).val : Lτ) = 0
  apply Lp.ext
  filter_upwards [P.ae_compression σ ν hI hu τ r hr ((π).action ((m : K) : G) (J y)),
    P.ae_componentCompactModel_compactLevi σ ν hI hu m (J y),
    ha.quasiMeasurePreserving.ae (P.ae_inclusion σ ν hI hu τ j hj y),Lp.coeFn_zero τ.Space 2 μ₀]
    with k hk hk' hk'' hz
  rw [hk,hk',hk'',hv (m₀ m) hg,hz]
  rfl

omit [U.Normal] in
private theorem inclusion_sum (s : G ⧸ U → P.compactLevi)
    (hs : ∀ y, ∑ a, σ.action (m₀ (s a)) (j (r (σ.action (m₀ (s a))⁻¹ y))) = y)
    (y : (π).Space) : ∑ a, (π).action ((s a : K) : G) (J (D ((π).action ((s a : K) : G)⁻¹ y))) = y := by
  have hF (x : (π).Space) : E₀ (J (D x)) =ᵐ[μ₀] fun k => (j.comp r) (E₀ x k) :=
    (P.ae_inclusion σ ν hI hu τ j hj (D x)).trans
      ((P.ae_compression σ ν hI hu τ r hr x).mono fun _ hk => congrArg j hk)
  have hc (a : G ⧸ U) := P.ae_componentCompactModel_conjugate σ ν hI hu (s a)
    (fun z => J (D z)) (j.comp r) hF y
  apply P.componentCompactModel_injective σ ν hI hu
  rw [map_sum]
  apply Lp.ext
  refine (Lp.coeFn_fun_finsetSum Finset.univ _).trans ?_
  filter_upwards [ae_all_iff.mpr hc] with k hk
  exact (Finset.sum_congr rfl fun a _ => hk a).trans (hs (E₀ y k))
end Maps

include hI hu in
/-- Normalized induction carries the coefficient coset model to induction
from the scalar extension of the connected parabolic representation. -/
theorem scalarExtensionInduction_of_componentCosetModel (hν : ∀ X, (ν X).re = 0)
    (hU : H ≤ U) (c : U) (m : P.compactLevi) (b : ℂ)
    (hc : (c : G) = ((m : K) : G)) (hz : ((m : K) : G) ∈ Subgroup.center G)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * c.val)
    (hm : P.HasComponentCosetModel σ τ U m b) :
    HilbertRepresentation.IsScalarExtensionInduction hU c b ρ π := by
  obtain ⟨s,j,r,hs,hj,hr,hb⟩ := hm
  let J' := P.componentInductionInclusion σ ν hI hu τ j hj
  let D' := P.componentInductionCompression σ ν hI hu τ r hr
  have h : (π).IsCosetResolution p₀ (fun a => ((s a : K) : G)) J' D' :=
    ⟨hs.1,P.compression_inclusion σ ν hI hu τ j r hj hr hs.2.1,
      P.inclusion_inner σ ν hI hu τ j r hj hr hs.2.2.1,
      P.compression_vanish σ ν hI hu τ j r hj hr hU hs.2.2.2.1,
      P.inclusion_sum σ ν hI hu τ j r hj hr s hs.2.2.2.2⟩
  refine h.scalarExtensionInduction (P.isUnitary_normalizedInduction σ ν hI hu hν) hg
    (P.inclusion_equivariant σ ν hI hu τ j hj) ?_
  intro x
  rw [hc]
  apply P.action_eq_smul_of_compactModel σ ν hI hu m hz
  filter_upwards [P.ae_inclusion σ ν hI hu τ j hj x] with k hk
  dsimp only [J']
  rw [hk,hb]

end Langlands.RealReductive.ParabolicPair
