import Langlands.Representation.RealReductive.ParabolicSplitCartan
import Langlands.Representation.RealReductive.CompactCartanBottomModel

/-! # Separation of split layers by transported Cartan characters -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Algebra Langlands.Algebra.HarishChandra LieModule
open scoped TensorProduct
open private isRealRegular_of_sortedWeightBasis from
  Langlands.Representation.RealReductive.CompactCartanShiftSpectrum
open private inducesCartanCharacter_of_centerProjection from
  Langlands.Representation.RealReductive.InducingCartanCharacter
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

namespace RealReductiveGroup
variable (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "U" => UniversalEnvelopingAlgebra ℂ L

/-- Every nonzero generalized block in the tensor has character given by
adding an occurring weight of the finite factor to the original parameter. -/
theorem exists_weight_of_tensorBlock [FiniteDimensional ℂ F]
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : HasSpecifiedInfinitesimalCharacter R dV (R.compactCartanCentralCharacter h𝔱 hΔ lam))
    (hs : (⨆ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace dF η) = ⊤)
    (γ : R.envelopingCenter →ₐ[ℂ] ℂ) (hγ : generalizedEigenspace (tensorLieAction dV dF) γ ≠ ⊥) :
    ∃ η : 𝔱 →ₗ[ℝ] ℂ, R.compactCartanWeightSpace dF η ≠ ⊥ ∧
      γ = R.compactCartanCentralCharacter h𝔱 hΔ (lam + η) := by
  have hchamber := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hchamber
  obtain ⟨S, α, hw, hb, -⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let hC : IsSplitCartan H := R.isSplitCartan_complexified splitCartanOfReductive 𝔱 h𝔱.1
  let ν := R.complexCartanForm (lam - rho Δ)
  have hν (z : R.envelopingCenter) (v : V) : UniversalEnvelopingAlgebra.lift ℂ dV (z : U) v =
      S.highestWeightCharacter hC.isLieAbelian ν z • v := by
    have he : R.compactCartanCentralCharacter h𝔱 hΔ (lam) =
        S.highestWeightCharacter hC.isLieAbelian ν :=
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb _
    rw [hV z, he, Algebra.algebraMap_eq_smul_one]
    rfl
  obtain ⟨I, _, b, wt, hwt⟩ := R.exists_basis_of_compactCartanWeightSpaces_span dF hs
  let η (i : I) := R.complexCartanForm (wt i)
  have heigen (i : I) (Y : H) : dF Y (b i) = η i Y • b i :=
    mem_lieHomWeightSpace.mp (R.compactCartanWeightSpace_eq_lieHomWeightSpace dF (wt i) ▸ hwt i) Y
  have hweyl := exists_perm_weightBasis b η heigen hC
  obtain ⟨i, hi⟩ := exists_eq_highestWeightCharacter_of_tensor_of_centralAction S hC
    (isRealRegular_of_sortedWeightBasis R S) dV dF ν hν b η heigen hweyl γ hγ
  have hne : R.compactCartanWeightSpace dF (wt i) ≠ ⊥ := fun h =>
    b.ne_zero i ((Submodule.mem_bot ℂ).mp (h ▸ hwt i))
  refine ⟨wt i, hne, hi.trans ?_⟩
  have hsum : ν + η i = R.complexCartanForm (lam + wt i - rho Δ) := by
    change R.complexCartanLinearExtension (lam - rho Δ) + R.complexCartanLinearExtension (wt i) =
      R.complexCartanLinearExtension (lam + wt i - rho Δ)
    rw [← map_add]
    congr 1
    abel
  rw [hsum, R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ hΔX₀ S hw hb]

end RealReductiveGroup

namespace ParabolicPair
variable {R : RealReductiveGroup A G} {P : ParabolicPair R}
  {H : LieSubalgebra ℝ R.lieAlgebra} {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra}
  {e : (P.splitPart × T) ≃ₗ[ℝ] H} (he : P.IsCartanLeviSplitting e)
  {C : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (C →ₗ[ℝ] ℂ)} {D : Set (T →ₗ[ℝ] ℂ)}
  {hc : R.IsCompactCartan C} {hΔ : R.IsPositiveSystem C Δ} {hh : R.IsCartanSubalgebra H}
  {f : (C →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℝ] ℂ)}
  (ht : P.zeroLevi.IsCompactCartan T) (hD : P.zeroLevi.IsPositiveSystem T D)
  (p : R.envelopingCenter →ₐ[ℂ] Subalgebra.center ℂ
    (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
  (hp : ∀ z : R.envelopingCenter,
    z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
      generatorRightIdeal P.complexNilradical.toSubmodule)
  {F : HilbertRepresentation.{v,max u v w} G}
  (hf : R.IsCartanWeightTransport hc hΔ hh (hilbertGKModule R F).lieAction f)

/-- The original inducing parameter and the bottom weight have specified
restrictions after transport to the Cartan sum. -/
def IsSplitCartanShift (e : (P.splitPart × T) ≃ₗ[ℝ] H)
    (f : (C →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℝ] ℂ)) (lam μ : C →ₗ[ℝ] ℂ)
    (ν ξ : P.ComplexDual) (seed η : T →ₗ[ℝ] ℂ) : Prop :=
  f (lam + μ) = joinCartanWeight e ν seed ∧ f (-μ) = joinCartanWeight e ξ η

variable {lam μ : C →ₗ[ℝ] ℂ} {ν ξ : P.ComplexDual} {seed η : T →ₗ[ℝ] ℂ}

theorem IsSplitCartanShift.target (h : IsSplitCartanShift e f lam μ ν ξ seed η) :
    f lam = joinCartanWeight e (ν + ξ) (seed + η) := by
  rw [joinCartanWeight_add, ← h.1, ← h.2, ← map_add, add_assoc, add_neg_cancel, add_zero]

include he hp hf in
/-- The projected character is identified by a single Cartan splitting. -/
theorem IsCartanLeviSplitting.inducedBlockCharacter_eq
    (hm : f lam = joinCartanWeight e ν seed) :
    P.inducedBlockCharacter p ν (P.zeroLevi.compactCartanCentralCharacter ht hD seed) =
      R.compactCartanCentralCharacter hc hΔ lam := by
  have hi : P.InducesCartanCharacter ν (P.zeroLevi.compactCartanCentralCharacter ht hD seed)
      (P.inducedBlockCharacter p ν (P.zeroLevi.compactCartanCentralCharacter ht hD seed)) :=
    inducesCartanCharacter_of_centerProjection p hp
  have h := hi he ht.1 hh (l := seed) (L := f lam)
    (P.zeroLevi.cartanSliceParameterCharacter_compact ht hD seed)
    (by rw [hm]; exact joinCartanWeight_apply e ν seed)
  exact h.symm.trans (hf.1 lam)

include he hp hf in
set_option maxHeartbeats 750000 in
/-- Dominance separates the bottom weight even among generalized central
blocks of different split layers. -/
theorem IsCartanLeviSplitting.unique_splitBlock [FiniteDimensional ℂ F.Space]
    (hm : IsSplitCartanShift e f lam μ ν ξ seed η)
    (him : ∀ X, (lam X).re = 0) (hd : R.IsDominant C Δ lam)
    (hw : R.HasPositiveRootShiftWeights Δ (-μ) (hilbertGKModule R F).lieAction)
    (X : GKModule.{u,v,s} P.zeroLevi)
    (hX : HasSpecifiedInfinitesimalCharacter P.zeroLevi X.lieAction
      (P.zeroLevi.compactCartanCentralCharacter ht hD seed))
    (ζ : P.ComplexDual) (δ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ)
    (hne : generalizedEigenspace (X.tensor (P.splitWeightFactor F ζ)).lieAction δ ≠ ⊥)
    (heq : P.inducedBlockCharacter p (ν + ζ) δ = R.compactCartanCentralCharacter hc hΔ lam) :
    ζ = ξ ∧ δ = P.zeroLevi.compactCartanCentralCharacter ht hD (seed + η) := by
  have hs : (⨆ γ : T →ₗ[ℝ] ℂ, P.zeroLevi.compactCartanWeightSpace
      (P.splitWeightFactor F ζ).lieAction γ) = ⊤ := by
    apply top_unique
    rw [← he.iSup_splitWeightFactor F hf hw.1 ζ]
    exact iSup₂_le fun γ _ => le_iSup _ γ
  obtain ⟨γ, hγ, rfl⟩ := P.zeroLevi.exists_weight_of_tensorBlock ht hD seed X.lieAction
    (P.splitWeightFactor F ζ).lieAction hX hs δ hne
  obtain ⟨ω, hω, hγω⟩ := (he.splitWeightFactor_ne_bot_iff F ht.1 hf hw.1 ζ γ).mp hγ
  have hshift : f (lam + μ + ω) = joinCartanWeight e (ν + ζ) (seed + γ) := by
    rw [map_add, hm.1, hγω, joinCartanWeight_add]
  have hchar := (he.inducedBlockCharacter_eq ht hD p hp hf hshift).symm.trans heq
  obtain ⟨roots, hroots, hwt⟩ := hw.2 ω hω
  have hsum : lam + μ + ω = lam + roots.sum := by rw [hwt]; abel
  rw [hsum] at hchar
  have hnil := R.eq_nil_of_traceCasimir_eq_of_add_sum_positive hc hΔ him hd hroots
    (DFunLike.congr_fun hchar R.traceCasimir)
  rw [hnil, List.sum_nil, add_zero] at hwt
  rw [hwt, hm.2] at hγω
  obtain ⟨rfl, rfl⟩ := joinCartanWeight_inj e hγω
  exact ⟨rfl, rfl⟩

include he hf in
theorem IsCartanLeviSplitting.splitWeight_bottom
    (hm : IsSplitCartanShift e f lam μ ν ξ seed η)
    (hF : R.IsHilbertBottomFactor Δ (-μ) F) :
    P.splitWeightSpace (P.realParabolicTensorFactor (hilbertGKModule R F).toPairModule) ξ ≠ ⊥ := by
  obtain ⟨_, _, x, hx, _, hline⟩ := hF
  obtain ⟨U,hU⟩ := hf.2
  have hu := hU (-μ) x (hline.symm ▸ Submodule.mem_span_singleton_self x)
  rw [hm.2] at hu
  obtain ⟨hξ, -⟩ := he.mem_splitWeightFactor F hu
  intro hzero
  exact hx (U.injective (((Submodule.mem_bot ℂ).mp (hzero ▸ hξ)).trans (map_zero U).symm))

attribute [local irreducible] normalizedInduction
include he hf in
set_option maxHeartbeats 800000 in
/-- Downward translation for a matched Cartan shift commutes with normalized
induction, provided the translated zero Levi block has the indicated model. -/
theorem IsCartanLeviSplitting.translation_normalizedInduction [ConnectedSpace G]
    (hI : R.IsInnerType) (hM : P.zeroLevi.IsInnerType)
    (hm : IsSplitCartanShift e f lam μ ν ξ seed η)
    (him : ∀ X, (lam X).re = 0) (hd : R.IsDominant C Δ lam)
    (hF : R.IsHilbertBottomFactor Δ (-μ) F)
    (σ τ : HilbertRepresentation.{v,max u v w} P.zeroLeviSubgroup)
    (hσ : IsAdmissibleLC σ.action P.zeroLevi.maximalCompact)
    (hτ : IsAdmissibleLC τ.action P.zeroLevi.maximalCompact)
    (hs : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi σ.toFrechet
      (P.zeroLevi.compactCartanCentralCharacter ht hD seed))
    (htau : HasInfinitesimalCharacterOnHarishChandraModule P.zeroLevi τ.toFrechet
      (P.zeroLevi.compactCartanCentralCharacter ht hD (seed + η)))
    (htrans : ((hilbertGKModule P.zeroLevi σ).translation (P.splitWeightFactor F ξ)
      (P.zeroLevi.compactCartanCentralCharacter ht hD (seed + η)) hM).IsEquivalent
        (hilbertGKModule P.zeroLevi τ)) :
    ((hilbertGKModule R (P.normalizedInduction σ ν)).translation (hilbertGKModule R F)
      (R.compactCartanCentralCharacter hc hΔ lam) hI).IsEquivalent
        (hilbertGKModule R (P.normalizedInduction τ (ν + ξ))) := by
  let : FiniteDimensional ℂ F.Space := hF.1
  obtain ⟨p, -, hp⟩ := P.realParabolicCenterProjectionFinite
  have hχ := he.inducedBlockCharacter_eq ht hD p hp hf hm.target
  let i : P.SplitWeight (P.realParabolicTensorFactor (hilbertGKModule R F).toPairModule) :=
    ⟨ξ, he.splitWeight_bottom hf hm hF⟩
  rw [← hχ]
  refine P.translation_normalizedInduction_of_uniqueSplitBlock F hF.2.1 hI hM p hp σ τ ν hσ hτ
    i (P.zeroLevi.compactCartanCentralCharacter ht hD (seed + η)) htau htrans ?_
  intro j δ hn hj
  obtain ⟨_, dσ, hdσ, hcσ⟩ := hs
  rw [hdσ.lieAction_eq (isHarishChandraModuleOf_harishChandra P.zeroLevi σ.toFrechet)] at hcσ
  obtain ⟨_, hx⟩ := hF.2.2
  have hu := he.unique_splitBlock ht hD p hp hf hm him hd hx.2.1 (hilbertGKModule P.zeroLevi σ)
    hcσ j.val δ hn (hj.trans hχ)
  exact ⟨Subtype.ext hu.1, hu.2⟩

end ParabolicPair
end Langlands.RealReductive
