import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCompactCellPairing
import Langlands.Representation.Jacquet.DynamicCasselmanConstantTerm

/-! # The constant term of a compact-picture coefficient supported in the open cell -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment Langlands.Jacquet
open Langlands.Haar

namespace Langlands.Plancherel.RationalDynamicSource

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]

attribute [local instance] sourceGlobalPointTopology sourceGlobalPointMeasurable
  sourceGlobalPointBorel sourceGlobalFieldT2 sourceGlobalPointTopologicalGroup
  sourceGlobalPointT2 sourceGlobalPointLocallyCompact sourceGlobalPointNonarchimedean
  sourceGlobalFieldSecondCountable sourceGlobalPointSecondCountable subgroupSecondCountableGlobal

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "P" => SubgroupFunctor.carrier (Dynamic.parabolic χ) (Over.mk (𝟙 (Spec (CommRingCat.of F))))
set_option hygiene false in
local notation "Uo" => unipotentPoints (oppositeCocharacter χ)

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ (dynamicLeviPoints χ) V)

/-- The Levi coefficient obtained by evaluating one vector at the identity and
integrating the other over the opposite compact trace at the inverse gamma scale. -/
def compactCellCoefficientConstantTerm (v₀ : V) (ℓ : Γ → V →ₗ[ℂ] ℂ) :
    dynamicLeviPoints χ → ℂ :=
  fun m => (gammaReal χ K hK : ℂ)⁻¹ *
    ∫ u in {u : Uo | (u : Γ) ∈ K}, ℓ (u : Γ) (σ m v₀) ∂radicalHaar (oppositeCocharacter χ) K hK

set_option maxHeartbeats 2400000 in
/-- The compact open-cell computation for the identity summand of the weak
expansion. The first function has the normalized Levi covariance and is fixed
by a compact open neighbourhood on the right. The second is supported in the
parabolic times the opposite compact trace. On each contracting tail the
normalized coefficient is the Levi coefficient integrated over that trace. -/
theorem isDynamicConstantTerm_compactCellCoefficient
    (hG : IsConnectedReductive G) (t : Fˣ) (ht : Tendsto (fun n : ℕ => (t : F) ^ n) atTop (𝓝 0))
    (v : Γ → V) (ℓ : Γ → V →ₗ[ℂ] ℂ)
    (hleft : ∀ (p : P), (p : Γ) ∈ K → ∀ g g' : Γ,
      ℓ ((p : Γ) * g) (v ((p : Γ) * g')) = ℓ g (v g'))
    (hLevi : ∀ (m : dynamicLeviPoints χ) (g : Γ),
      v ((m : Γ) * g) = dynamicHalfModulus χ m • σ m (v g))
    (hfixed : ∃ J : OpenSubgroup Γ, ∀ g j : Γ, j ∈ J → v (g * j) = v g)
    (hmeas : ∀ x : Γ, StronglyMeasurable (fun k : Γ => ℓ k (v (k * x))))
    (hsupp : ∀ g : Γ, ℓ g ≠ 0 → ∃ p : P, ∃ u : Uo, (u : Γ) ∈ K ∧ g = (p : Γ) * (u : Γ)) :
    IsDynamicConstantTerm χ t
      (fun x => ∫ k in (K : Set Γ), ℓ k (v (k * x)) ∂ambientHaar K hK)
      (compactCellCoefficientConstantTerm χ K hK σ (v 1) ℓ) := by
  have := hG.smooth
  obtain ⟨J, hJ⟩ := hfixed
  intro m
  let C : Set Γ := {u : Γ | u ∈ K ∧ u ∈ Uo}
  let conj : Γ → Γ := fun u => (m : Γ)⁻¹ * u * (m : Γ)
  have hC : IsCompact C := hK.inter_right (isClosed_unipotentPoints (oppositeCocharacter χ))
  have hconj : Continuous conj := (continuous_const.mul continuous_id).mul continuous_const
  have hCU : conj '' C ⊆ (Uo : Set Γ) := by
    rintro _ ⟨u, hu, rfl⟩
    have hm : (m : Γ)⁻¹ ∈ Subgroup.normalizer Uo :=
      dynamicLeviPoints_le_normalizer_oppositeRadical χ (inv_mem m.property)
    have h := (Subgroup.mem_normalizer_iff.mp hm u).mp hu.2
    rw [inv_inv] at h
    exact h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_cocharPoint_pow_conj_mem_ambient (oppositeCocharacter χ) t ht (conj '' C)
      (hC.image hconj) hCU J (J.isOpen.mem_nhds J.one_mem))
  refine ⟨N, fun n hn => ?_⟩
  let x : dynamicLeviPoints χ := m * dynamicCocharPoint χ t ^ n
  have hmove (u : Uo) (hu : (u : Γ) ∈ K) : (x : Γ)⁻¹ * (u : Γ) * (x : Γ) ∈ J := by
    have h := hN n hn (conj u) ⟨u, ⟨hu, u.property⟩, rfl⟩
    change cocharPoint (Dynamic.inverseCocharacter χ) t ^ n * conj u *
      (cocharPoint (Dynamic.inverseCocharacter χ) t ^ n)⁻¹ ∈ J at h
    rw [cocharPoint_inverseCocharacter, inv_pow, inv_inv] at h
    convert h using 1
    change ((m : Γ) * cocharPoint χ t ^ n)⁻¹ * (u : Γ) * ((m : Γ) * cocharPoint χ t ^ n) = _
    simp only [conj, mul_inv_rev, mul_assoc]
  let ψ : Γ → ℂ := fun k => ℓ k (v (k * (x : Γ)))
  have hcell := compactOppositeCellIntegral χ K hK hG ψ (hmeas x)
    (fun p hp g => by simpa only [ψ, mul_assoc] using hleft p hp g (g * (x : Γ)))
    (fun g hg => hsupp g (fun h => hg (by simp [ψ, h])))
  have heval (u : Uo) (hu : (u : Γ) ∈ K) :
      ψ u = dynamicHalfModulus χ x * ℓ (u : Γ) (σ x (v 1)) := by
    have he : (u : Γ) * (x : Γ) = (x : Γ) * ((x : Γ)⁻¹ * (u : Γ) * (x : Γ)) := by group
    change ℓ (u : Γ) (v ((u : Γ) * (x : Γ))) = _
    have hv := hJ 1 _ (hmove u hu)
    rw [one_mul] at hv
    rw [he, hLevi, hv, map_smul, smul_eq_mul]
  have htrace : MeasurableSet {u : Uo | (u : Γ) ∈ K} :=
    K.isOpen.measurableSet.preimage measurable_subtype_coe
  change (dynamicHalfModulus χ x)⁻¹ * (∫ k in (K : Set Γ), ψ k ∂ambientHaar K hK) =
    compactCellCoefficientConstantTerm χ K hK σ (v 1) ℓ x
  rw [hcell, setIntegral_congr_fun htrace heval, integral_const_mul,
    compactCellCoefficientConstantTerm]
  have hδ := dynamicHalfModulus_ne_zero χ x
  rw [mul_left_comm]
  congr 1
  rw [← mul_assoc, inv_mul_cancel₀ hδ, one_mul]

end Langlands.Plancherel.RationalDynamicSource
