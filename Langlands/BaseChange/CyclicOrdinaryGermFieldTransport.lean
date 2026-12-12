import Langlands.BaseChange.CyclicCompactGermUniqueness
import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.SphericalHeckeFieldPullback
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.LocalField.RingEquivTransport

/-! # Transport of ordinary slope-zero germs under a field isomorphism -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko.SplitTypeJacquet GeneralLinear MeasureTheory QuotientIntegration RotationCosetTables
open TraceFormula Unramified ValuativeRel

universe u v w z

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Tests

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  (e : F.Carrier ≃ₐ[Padic p] E.Carrier)

local notation "φ" => padicMatrixFieldEquiv F E e

private theorem valuation_le_one_fieldMap (x : F.Carrier) :
    valuation E.Carrier (e x) ≤ 1 ↔ valuation F.Carrier x ≤ 1 :=
  LocalField.valuation_le_one_map_iff e.toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv F E e)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv E F e.symm) x

private theorem valuation_lt_one_fieldMap (x : F.Carrier) :
    valuation E.Carrier (e x) < 1 ↔ valuation F.Carrier x < 1 :=
  LocalField.valuation_lt_one_map_iff e.toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv F E e)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv E F e.symm) x

theorem padicMatrixFieldEquiv_mem_standardMaximalCompact_iff {n : ℕ}
    (g : GeneralLinear n F.Carrier) :
    φ n g ∈ standardMaximalCompact E.Carrier n ↔ g ∈ standardMaximalCompact F.Carrier n := by
  rw [GeneralLinearGroup.mem_integralSubgroup, GeneralLinearGroup.mem_integralSubgroup,
    ← map_inv (φ n)]
  change ((∀ i j, valuation E.Carrier (e (g i j)) ≤ 1) ∧
      (∀ i j, valuation E.Carrier (e (g⁻¹ i j)) ≤ 1)) ↔
    (∀ i j, valuation F.Carrier (g i j) ≤ 1) ∧ (∀ i j, valuation F.Carrier (g⁻¹ i j) ≤ 1)
  simp only [valuation_le_one_fieldMap F E e]

theorem padicMatrixFieldEquiv_mem_J0_iff {n : ℕ} (X : BlockShape n)
    (g : GeneralLinear n F.Carrier) :
    φ n g ∈ J0 E.Carrier (blkOf X) ↔ g ∈ J0 F.Carrier (blkOf X) := by
  have h (x : GeneralLinear n F.Carrier) :
      InOrd (blkOf X) (φ n x).val ↔ InOrd (blkOf X) x.val := by
    unfold InOrd
    change (∀ i j, valuation E.Carrier (e (x i j)) ≤ 1 ∧
      (blkOf X j < blkOf X i → valuation E.Carrier (e (x i j)) < 1)) ↔ _
    simp only [valuation_le_one_fieldMap F E e, valuation_lt_one_fieldMap F E e]
  change (InOrd (blkOf X) (φ n g).val ∧ InOrd (blkOf X) ((φ n g)⁻¹).val) ↔
    InOrd (blkOf X) g.val ∧ InOrd (blkOf X) g⁻¹.val
  rw [← map_inv (φ n), h, h]

private theorem subgroup_map_eq_of_mem_iff {G G' : Type*} [Group G] [Group G']
    (f : G ≃* G') (H : Subgroup G) (H' : Subgroup G') (h : ∀ g, f g ∈ H' ↔ g ∈ H) :
    H.map f.toMonoidHom = H' := by
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  rw [Subgroup.mem_map_equiv, f.symm_apply_apply, h]

/-- In slope zero the index-normalized rotation test transports by the
entrywise isomorphism, independently of the two uniformizers. -/
theorem rotationCosetTest_zero_padicMatrixFieldEquiv {n : ℕ}
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[E.Carrier]} (hπ' : Irreducible π')
    (X : BlockShape n) (g : GeneralLinear n F.Carrier) :
    rotationCosetTest hπ' X 0 (φ n g) = rotationCosetTest hπ X 0 g := by
  classical
  have hJ := subgroup_map_eq_of_mem_iff (φ n).toMulEquiv _ _
    (padicMatrixFieldEquiv_mem_J0_iff F E e X)
  have hK := subgroup_map_eq_of_mem_iff (φ n).toMulEquiv _ _
    (padicMatrixFieldEquiv_mem_standardMaximalCompact_iff F E e)
  have hI : (J0 E.Carrier (blkOf X)).relIndex (standardMaximalCompact E.Carrier n) =
      (J0 F.Carrier (blkOf X)).relIndex (standardMaximalCompact F.Carrier n) := by
    rw [← hJ, ← hK]
    exact Subgroup.relIndex_map_map_of_injective (f := (φ n).toMulEquiv.toMonoidHom)
      _ _ (φ n).injective
  simp only [rotationCosetTest_apply, zpow_zero, inv_one, one_mul, hI,
    padicMatrixFieldEquiv_mem_J0_iff F E e X]

end Tests

/-- The ordinary germ coefficients of slope zero agree under an entrywise
field isomorphism with the transported quotient measure. -/
def CyclicOrdinaryGermFieldTransportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
    (e : F.Carrier ≃ₐ[Padic p] E.Carrier) {n s : ℕ} (hN : 1 * (1 * s) = n + 1)
    {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {π' : 𝒪[E.Carrier]} (hπ' : Irreducible π')
    (μ : Measure (GeneralLinear (n + 1) F.Carrier)) [μ.IsHaarMeasure]
    (μ' : Measure (GeneralLinear (n + 1) E.Carrier)) [μ'.IsHaarMeasure]
    (γ : GeneralLinear (n + 1) F.Carrier) (ν : Measure (LeftQuotient (glCentralizer γ))),
    let φ := padicMatrixFieldEquiv F E e (n + 1)
    let η := twistedOrbitQuotientEquiv φ (.id _) (.id _) (fun _ => rfl) γ
    ∀ (germs germs' : s.Partition → ℂ),
    IsCyclicCompactGermExpansion.{u,w} F hN Nat.one_pos Nat.one_pos hπ 1 μ γ ν 0 1 germs →
    IsCyclicCompactGermExpansion.{v,z} E hN Nat.one_pos Nat.one_pos hπ' 1 μ' (φ γ)
      (ν.map η) 0 1 germs' →
    germs = germs'

set_option maxHeartbeats 1500000 in
theorem cyclicOrdinaryGermFieldTransport : CyclicOrdinaryGermFieldTransportStatement.{u,v,w,z} := by
  intro p _ F E e n s hN π hπ π' hπ' μ _ μ' _ γ ν φ η germs germs' hg hg'
  apply howeGermShapePairing_injective s
  funext X
  have hc : F.canonicalTopologicalData.ord ((1 : F.Carrierˣ) : F.Carrier) = -(0 : ℤ) := by
    simp only [Units.val_one, PadicField.TopologicalData.ord_one, neg_zero]
  have hc' : E.canonicalTopologicalData.ord ((1 : E.Carrierˣ) : E.Carrier) = -(0 : ℤ) := by
    simp only [Units.val_one, PadicField.TopologicalData.ord_one, neg_zero]
  have h := cyclicCompactGermExpansion_rotation_value.{u,w} F hN Nat.one_pos Nat.one_pos
    hπ 1 μ γ ν 0 1 hc germs hg X
  have h' := cyclicCompactGermExpansion_rotation_value.{v,z} E hN Nat.one_pos Nat.one_pos
    hπ' 1 μ' (φ γ) (ν.map η) 0 1 hc' germs' hg' X
  simp only [Int.zero_mul, Int.mul_zero, sub_zero, zpow_zero, one_mul, kappaOrbitalIntegral_one] at h h'
  let B := repeatShape (scaleShape X 1 (1 * s) rfl Nat.one_pos) 1 (n + 1) hN
  have hmap := (integrable_and_twistedOrbitalIntegral_map_equiv φ (.id _) (.id _)
    (fun _ => rfl) γ ν (rotationCosetTest hπ' B 0)).2
  change orbitalIntegral (φ γ) (ν.map η) (rotationCosetTest hπ' B 0) =
    orbitalIntegral γ ν (rotationCosetTest hπ' B 0 ∘ φ) at hmap
  have htest : (rotationCosetTest hπ' B 0 : GeneralLinear (n + 1) E.Carrier → ℂ) ∘ φ =
      rotationCosetTest hπ B 0 :=
    funext (rotationCosetTest_zero_padicMatrixFieldEquiv F E e hπ hπ' B)
  rw [htest] at hmap
  exact h.symm.trans (hmap.symm.trans h')

end Langlands.BaseChange
