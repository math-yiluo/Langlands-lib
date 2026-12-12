import Langlands.BaseChange.Unitary.SimilitudeElementaryIwahori
import Langlands.Representation.Hecke.DoubleCoset

/-! # Hyperspecial elementary supports at a common congruence level -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.Hecke Langlands.Jacquet Langlands.Shimura Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {d : ℕ} (C : SimilitudeModel S (d + 1))

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

omit [IsTopologicalRing S] [T2Space S] in
private theorem isClosed_diagonalTorus : IsClosed (C.T : Set C.G) :=
  ((BlockShape.singletons (d + 1)).isClosed_leviSubgroup C.M).preimage C.continuous_linearMatrix

variable {π : Sˣ} (p : C.PositiveElementaryParameter π) (σ : MulAut C.G)

private def translateByHyperspecial (k : C.K.subgroup) : C.G ≃ₜ C.G :=
  (Homeomorph.mulLeft k.val⁻¹).trans (Homeomorph.mulRight (σ k.val))

private theorem elementarySupport_eq_iUnion
    (H : StrictIwahoriFiltration C.diagonalCongruence C.N C.T C.oppositeRadical p.t.val σ)
    (hσ : Continuous σ) :
    elementarySupport C.K C.T p.t.val σ =
      ⋃ k : C.K.subgroup, translateByHyperspecial C σ k ''
        TestFunction.doubleCosetSet C.diagonalLevel.openSubgroup p.t.val := by
  have hD := H.doubleCoset_eq_twistedLeviSaturation C.torus_le_normalizer_upper
    C.diagonalLevel.isCompact (C.diagonalLevel.isCompact.inter_right (isClosed_diagonalTorus C)) hσ
  ext x
  simp only [elementarySupport, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨k, hk, m, hm, rfl⟩
    refine ⟨⟨k, hk⟩, m * p.t.val, ?_, ?_⟩
    · change m * p.t.val ∈ DoubleCoset.doubleCoset p.t.val
        (C.diagonalCongruence : Set C.G) (C.diagonalCongruence : Set C.G)
      rw [hD]
      have hm' : m ∈ C.diagonalCongruence ⊓ C.T := C.diagonalCongruence_inf_torus.symm ▸ hm
      exact ⟨1, one_mem _, m, hm', by
        simpa only [inv_one, one_mul, map_one, mul_one] using (C.torus_commute p.t ⟨m, hm.2⟩).eq⟩
    · change k⁻¹ * (m * p.t.val) * σ k = k⁻¹ * m * p.t.val * σ k
      group
  · rintro ⟨⟨k, hk⟩, y, hy, rfl⟩
    change y ∈ DoubleCoset.doubleCoset p.t.val
      (C.diagonalCongruence : Set C.G) (C.diagonalCongruence : Set C.G) at hy
    rw [hD] at hy
    obtain ⟨i, hi, m, hm, rfl⟩ := hy
    refine ⟨i * k, C.K.subgroup.mul_mem (C.diagonalCongruence_le_K hi) hk, m,
      C.diagonalCongruence_inf_torus ▸ hm, ?_⟩
    change k⁻¹ * (i⁻¹ * p.t.val * m * σ i) * σ k = (i * k)⁻¹ * m * p.t.val * σ (i * k)
    have htm : p.t.val * m = m * p.t.val := (C.torus_commute p.t ⟨m, hm.2⟩).eq
    rw [mul_assoc i⁻¹ p.t.val m, htm, map_mul]
    group

/-- Strict elementary support is open because it is a union of translates of
the open double coset of the diagonal reduction subgroup. -/
theorem isOpen_elementarySupport_of_filtration
    (H : StrictIwahoriFiltration C.diagonalCongruence C.N C.T C.oppositeRadical p.t.val σ)
    (hσ : Continuous σ) : IsOpen (elementarySupport C.K C.T p.t.val σ) := by
  rw [C.elementarySupport_eq_iUnion p σ H hσ]
  exact isOpen_iUnion fun k => (translateByHyperspecial C σ k).isOpenMap _
    (TestFunction.isOpen_doubleCosetSet _ _)

/-- The first principal congruence makes all strict elementary tests
bi-invariant when the coefficient action preserves the hyperspecial. -/
theorem elementaryTest_mem_biInvariant_of_filtration
    (H : StrictIwahoriFiltration C.diagonalCongruence C.N C.T C.oppositeRadical p.t.val σ)
    (hσ : Continuous σ) (hK : ∀ k ∈ C.K.subgroup, σ k ∈ C.K.subgroup)
    (ho : IsOpen (elementarySupport C.K C.T p.t.val σ)) :
    elementaryTest C.K C.T p.t.val σ C.normalizedHaar (isClosed_diagonalTorus C) hσ ho ∈
      TestFunction.biInvariant C.firstPrincipalLevel.subgroup C.firstPrincipalLevel.subgroup := by
  let P := C.productPrincipalLevel 1
  let A := elementarySupport C.K C.T p.t.val σ
  let U := TestFunction.doubleCosetSet C.diagonalLevel.openSubgroup p.t.val
  have hu : A = ⋃ k : C.K.subgroup, translateByHyperspecial C σ k '' U :=
    C.elementarySupport_eq_iUnion p σ H hσ
  have hc {k j : C.G} (hk : k ∈ C.K.subgroup) (hj : j ∈ P) : k * j * k⁻¹ ∈ P :=
    (Subgroup.mem_normalizer_iff.1 (C.K_le_normalizer_principalLevel 1 hk) j).1 hj
  have left {x j : C.G} (hj : j ∈ P) (hx : x ∈ A) : j * x ∈ A := by
    rw [hu, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, y, hy, rfl⟩ := hx
    let b : C.diagonalLevel.openSubgroup :=
      ⟨k.val * j * k.val⁻¹, C.principalLevel_one_le_diagonalCongruence (hc k.property hj)⟩
    refine ⟨k, b.val * y, (TestFunction.mul_mem_doubleCosetSet_left _ _ b y).2 hy, ?_⟩
    change k.val⁻¹ * (b.val * y) * σ k.val = j * (k.val⁻¹ * y * σ k.val)
    dsimp only [b]
    group
  have right {x j : C.G} (hj : j ∈ P) (hx : x ∈ A) : x * j ∈ A := by
    rw [hu, Set.mem_iUnion] at hx ⊢
    obtain ⟨k, y, hy, rfl⟩ := hx
    let b : C.diagonalLevel.openSubgroup :=
      ⟨σ k.val * j * (σ k.val)⁻¹, C.principalLevel_one_le_diagonalCongruence (hc (hK _ k.property) hj)⟩
    refine ⟨k, y * b.val, (TestFunction.mul_mem_doubleCosetSet_right _ _ b y).2 hy, ?_⟩
    change k.val⁻¹ * (y * b.val) * σ k.val = (k.val⁻¹ * y * σ k.val) * j
    dsimp only [b]
    group
  have he (x y : C.G) (hxy : x ∈ A ↔ y ∈ A) :
      elementaryTest C.K C.T p.t.val σ C.normalizedHaar (isClosed_diagonalTorus C) hσ ho x =
      elementaryTest C.K C.T p.t.val σ C.normalizedHaar (isClosed_diagonalTorus C) hσ ho y := by
    simp only [elementaryTest_apply]
    change _ * A.indicator _ x = _ * A.indicator _ y
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hxy.1 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hxy.2 hx)]
  refine ⟨fun j x => he _ _ ⟨fun hx => ?_, left j.property⟩,
    fun j x => he _ _ ⟨fun hx => ?_, right j.property⟩⟩
  · simpa only [inv_mul_cancel_left] using left (P.inv_mem j.property) hx
  · simpa only [mul_inv_cancel_right] using right (P.inv_mem j.property) hx

end Langlands.BaseChange.Unitary.SimilitudeModel
