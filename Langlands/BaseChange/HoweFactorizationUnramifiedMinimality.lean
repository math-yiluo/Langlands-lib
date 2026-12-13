import Langlands.BaseChange.TameHoweFactorization
import Langlands.BaseChange.CyclicInductionTransferFactorShift
import Langlands.BushnellKutzko.ConductorUpperBound
import Langlands.Weil.Local.ExtensionResidue

/-! # The root-of-unity minimality criterion after unramified base change -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField PadicField.TopologicalData ValuativeRel
open Langlands.BaseChange.TameHoweFactorization Langlands.Unramified Langlands.Weil.Local
open scoped IntermediateField

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]

local notation "K" => F.Carrier
local notation "L" => E.Carrier

private theorem irreducible_of_canonical_ord_eq_one {x : 𝒪[L]}
    (hx : E.canonicalTopologicalData.ord (x : L) = 1) : Irreducible x := by
  have hx0 : (x : L) ≠ 0 := by
    intro h
    rw [h, E.canonicalTopologicalData.ord_zero] at hx
    exact zero_ne_one hx
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[L]
  obtain ⟨u, hu⟩ := exists_eq_zpow_ordOf_mul hϖ hx0
  rw [ordOf_eq_ord E hϖ hx0, hx, zpow_one] at hu
  have h : Associated ϖ x := ⟨u, Subtype.ext hu.symm⟩
  exact h.irreducible hϖ

/-- The image of a uniformizer in the integer ring of an unramified extension is a uniformizer. -/
theorem irreducible_extensionIntegerMap_of_unramified
    (hu : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    {π : 𝒪[K]} (hπ : Irreducible π) :
    Irreducible (extensionIntegerMap F E (IsScalarTower.toAlgHom (Padic p) K L) π) := by
  apply irreducible_of_canonical_ord_eq_one E
  change E.canonicalTopologicalData.ord (algebraMap K L (π : K)) = 1
  rw [ord_unramified_algebraMap_eq F E hu, ord_coe_of_irreducible F hπ]

/-- A factor satisfying the tame root-of-unity criterion is minimal in the simple extension
it generates after unramified extension of the base. The ramification index and order in
that simple extension are those in the root-of-unity equation. -/
def HoweFactorizationUnramifiedMinimalityStatement : Prop :=
  have := ‹FiniteDimensional F.Carrier E.Carrier›;
  have := ‹IsScalarTower (Padic p) F.Carrier E.Carrier›;
  ∀ (_hu : F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex)
    (A : Type w) [Field A] [Algebra K A] [Algebra L A] [IsScalarTower K L A]
    [FiniteDimensional L A] {π : 𝒪[K]}, Irreducible π →
    ∀ {δ ζ : A} {N n : ℕ} {a : ℤ},
      IsUnit (N : 𝒪[K]) → ζ ^ N = 1 → 0 < n → Int.gcd a n = 1 →
      δ ^ n = algebraMap K A (π : K) ^ a * ζ →
      let D := L⟮δ⟯
      let δ₀ := AdjoinSimple.gen L δ
      IsMinimalOver L D δ₀ ∧ subfieldRamificationIndex L D = n ∧
        subfieldNormalizedValuation L D δ₀ = a

set_option maxHeartbeats 1500000 in
theorem howeFactorizationUnramifiedMinimality :
    HoweFactorizationUnramifiedMinimalityStatement.{u,v,w} F E := by
  intro hu A _ _ _ _ _ π hπ δ ζ N n a hN hζ hn ha hδ D δ₀
  let i := extensionIntegerMap F E (IsScalarTower.toAlgHom (Padic p) K L)
  let πL : 𝒪[L] := i π
  have hπL : Irreducible πL := irreducible_extensionIntegerMap_of_unramified F E hu hπ
  have hNL : IsUnit (N : 𝒪[L]) := by
    simpa only [map_natCast] using hN.map i
  have hπA : algebraMap K A (π : K) ≠ 0 :=
    (map_ne_zero (algebraMap K A)).mpr (coe_uniformizer_ne_zero hπ)
  let ζ₀ : D := δ₀ ^ n * algebraMap L D (πL : L) ^ (-a)
  have hcoe : (ζ₀ : A) = ζ := by
    change δ ^ n * (algebraMap L A (algebraMap K L (π : K))) ^ (-a) = ζ
    rw [← IsScalarTower.algebraMap_apply K L A, hδ, mul_comm _ ζ, mul_assoc,
      ← zpow_add₀ hπA, add_neg_cancel, zpow_zero, mul_one]
  have hζ₀ : ζ₀ ^ N = 1 := by
    apply Subtype.ext
    change (ζ₀ : A) ^ N = 1
    rw [hcoe, hζ]
  have hδ₀ : δ₀ ^ n = algebraMap L D (πL : L) ^ a * ζ₀ := by
    apply Subtype.ext
    change δ ^ n = (algebraMap L A (algebraMap K L (π : K))) ^ a * (ζ₀ : A)
    rw [← IsScalarTower.algebraMap_apply K L A, hcoe, hδ]
  have hint : IsIntegral L δ := Algebra.IsIntegral.isIntegral _
  have hgen : Algebra.adjoin L ({δ₀} : Set D) = ⊤ := by
    change Algebra.adjoin L ({AdjoinSimple.gen L δ} : Set L⟮δ⟯) = ⊤
    rw [← adjoin.powerBasis_gen hint]
    exact (adjoin.powerBasis hint).adjoin_gen_eq_top
  exact isMinimalOver_of_pow_eq_mul_rootOfUnity hgen hNL hζ₀ hπL hn ha hδ₀

end Langlands.BaseChange
