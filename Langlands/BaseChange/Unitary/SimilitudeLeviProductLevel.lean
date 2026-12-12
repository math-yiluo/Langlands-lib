import Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates
import Langlands.BaseChange.Unitary.SimilitudeSplitLevel

/-! # Hyperspecial levels in similitude Levi product coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Langlands.GeneralLinear Langlands.Shimura

open private scalarMatrixUnits scalarMatrixUnits_entry inverseAdjointOppositeBlock_entry from
  Langlands.BaseChange.Unitary.SimilitudeLeviProductCoordinates

namespace Langlands.BaseChange.Unitary.SimilitudeModel

universe u v r

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n) (B : BlockShape n)

/-- The product of the integer rings of the coefficient fields. -/
def coefficientIntegers : Subring C.M where
  carrier := {x | ∀ w, x w ∈ (C.unitary.localData w).Integers}
  mul_mem' hx hy w := mul_mem (hx w) (hy w)
  one_mem' _ := one_mem _
  add_mem' hx hy w := add_mem (hx w) (hy w)
  zero_mem' _ := zero_mem _
  neg_mem' hx w := neg_mem (hx w)

theorem hasCompactPowers_iff_mem_coefficientIntegers (x : C.M) :
    HasCompactPowers x ↔ x ∈ C.coefficientIntegers := by
  rw [HasCompactPowers.pi_iff]
  exact forall_congr' fun w => HasCompactPowers.iff_mem_integers (C.unitary.localData w) (x w)

private theorem coefficientConjugation_mem_coefficientIntegers {x : C.M}
    (hx : x ∈ C.coefficientIntegers) :
    C.unitary.coefficientConjugation x ∈ C.coefficientIntegers := by
  intro w
  exact (LocalField.valuation_le_one_map_iff (C.unitary.c w) (C.unitary.continuous_c w)
    (C.unitary.continuous_c_symm w) (x (C.unitary.bar w))).mpr (hx (C.unitary.bar w))

private theorem inverseAdjointOppositeBlock_mem_integral (hB : B.reverse = B)
    (i : Fin B.length) (x : GeneralLinear (B.size i.rev) C.M)
    (hx : x ∈ GeneralLinearGroup.integralSubgroup _ C.coefficientIntegers) :
    C.inverseAdjointOppositeBlock B hB i x ∈
      GeneralLinearGroup.integralSubgroup _ C.coefficientIntegers := by
  rw [GeneralLinearGroup.mem_integralSubgroup] at hx ⊢
  constructor
  · intro a b
    rw [inverseAdjointOppositeBlock_entry]
    exact C.coefficientConjugation_mem_coefficientIntegers (hx.2 _ _)
  · intro a b
    rw [← map_inv, inverseAdjointOppositeBlock_entry, inv_inv]
    exact C.coefficientConjugation_mem_coefficientIntegers (hx.1 _ _)

private theorem scalarMatrixUnits_mem_integral (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (k : ℕ) {μ : Sˣ}
    (hμ : μ ∈ O.toSubmonoid.units) :
    scalarMatrixUnits C k μ ∈ GeneralLinearGroup.integralSubgroup _ C.coefficientIntegers := by
  have hs (s : S) (h : s ∈ O) : C.scalar s ∈ C.coefficientIntegers :=
    (C.hasCompactPowers_iff_mem_coefficientIntegers _).mp
      (((hO s).mpr h).map C.scalar.toMonoidHom C.scalar_closedEmbedding.continuous)
  have h (s : Sˣ) (hsO : s.val ∈ O) (i j : Fin k) :
      scalarMatrixUnits C k s i j ∈ C.coefficientIntegers := by
    rw [scalarMatrixUnits_entry]
    split
    · exact hs s.val hsO
    · exact zero_mem _
  rw [GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
  exact ⟨h μ hμ.1, h μ⁻¹ hμ.2⟩

private theorem mem_integral_leviEmbedding_iff (x : B.Levi C.M) :
    B.leviEmbedding C.M x ∈ GeneralLinearGroup.integralSubgroup (Fin n) C.coefficientIntegers ↔
      ∀ i, x i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i)) C.coefficientIntegers := by
  have he (y : B.Levi C.M) :
      (∀ a b, B.leviEmbedding C.M y a b ∈ C.coefficientIntegers) ↔
        ∀ i a b, y i a b ∈ C.coefficientIntegers := by
    constructor
    · intro h i a b
      rw [← B.leviEmbedding_apply_same C.M y i]
      exact h (B.index i a) (B.index i b)
    · intro h a b
      obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective a
      obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective b
      change B.leviEmbedding C.M y (B.index i a) (B.index j b) ∈ C.coefficientIntegers
      by_cases hij : i = j
      · subst j
        rw [B.leviEmbedding_apply_same]
        exact h i a b
      · rw [B.leviEmbedding_apply_ne C.M y a b hij]
        exact zero_mem _
  simp only [GeneralLinearGroup.mem_integralSubgroup, ← map_inv, he, Pi.inv_apply, forall_and]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Hyperspecial membership is integrality of the matrix and its inverse over
the product of the coefficient integer rings. -/
theorem mem_K_iff_integral_linearMatrix (g : C.G) :
    g ∈ C.K.subgroup ↔ C.linearMatrix g ∈
      GeneralLinearGroup.integralSubgroup (Fin n) C.coefficientIntegers := by
  change ((∀ w i j, (C.matrixUnit g).val w i j ∈ (C.unitary.localData w).Integers) ∧
    (∀ w i j, (C.matrixUnit g).inv w i j ∈ (C.unitary.localData w).Integers)) ↔ _
  rw [GeneralLinearGroup.mem_integralSubgroup]
  exact and_congr (⟨fun h i j w => h w i j, fun h w i j => h i j w⟩)
    (⟨fun h i j w => h w i j, fun h w i j => h i j w⟩)

private theorem multiplier_mem_integral_units (O : Subring S)
    (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) {g : C.G} (hg : g ∈ C.K.subgroup) :
    C.multiplier g ∈ O.toSubmonoid.units := by
  have h (x : C.G) (hx : x ∈ C.K.subgroup) : (C.multiplier x).val ∈ O := by
    have hpow : HasCompactPowers x := ⟨C.K.subgroup, C.K.isCompact, fun k => pow_mem hx k⟩
    exact (hO _).mp (hpow.map ((Units.coeHom S).comp C.multiplier)
      (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)))
  change (C.multiplier g).val ∈ O ∧ (C.multiplier g)⁻¹.val ∈ O
  exact ⟨h g hg, by simpa only [map_inv] using h g⁻¹ (inv_mem hg)⟩

/-- The hyperspecial level of a standard Levi in uniform coordinates is
the product of the integral linear levels and the integral middle level. -/
theorem mem_leviLevel_iff_product (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
    (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (g : C.standardLevi P) :
    let x := C.leviProductEquiv B P hP hB g
    g ∈ (C.leviLevel P).subgroup ↔
      (∀ i : LeadingBlock B, x.1 i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i.val))
        C.coefficientIntegers) ∧
      (∀ i : MiddleBlock B, x.2.val.1 i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i.val))
        C.coefficientIntegers) ∧
      x.2.val.2 ∈ O.toSubmonoid.units := by
  dsimp only
  simp only [leviProductEquiv_leading, leviProductEquiv_middle, leviProductEquiv_multiplier]
  let x := C.leviBlocks B P hP g
  let μ := C.multiplier g.val
  have hall : g.val ∈ C.K.subgroup ↔
      ∀ i, x i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i)) C.coefficientIntegers := by
    rw [C.mem_K_iff_integral_linearMatrix, ← C.leviEmbedding_leviBlocks B P hP]
    exact C.mem_integral_leviEmbedding_iff B x
  change g.val ∈ C.K.subgroup ↔ _
  constructor
  · intro hg
    exact ⟨fun i => hall.mp hg i.val, fun i => hall.mp hg i.val,
      C.multiplier_mem_integral_units O hO hg⟩
  · rintro ⟨hleft, hmid, hμ⟩
    apply hall.mpr
    intro i
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · exact hleft ⟨i, hi⟩
    · exact hmid ⟨i, hi⟩
    · have hp : (x, μ) ∈ C.blockSimilitudes B hB := (C.leviBlockEquiv B P hP hB g).property
      have he := (C.mem_blockSimilitudes_iff B hB (x, μ)).mp hp i
      change x i ∈ _
      rw [show x i = scalarMatrixUnits C (B.size i) μ *
        C.inverseAdjointOppositeBlock B hB i (x i.rev) from he]
      have hrev : i.rev < i.rev.rev := by simpa only [Fin.rev_rev] using hi
      exact mul_mem (C.scalarMatrixUnits_mem_integral O hO _ hμ)
        (C.inverseAdjointOppositeBlock_mem_integral B hB i _ (hleft ⟨i.rev, hrev⟩))

/-- With a middle block, the product level has a smaller hyperspecial
similitude factor. -/
theorem mem_leviLevel_iff_product_middle (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
    (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (g : C.standardLevi P)
    (j : MiddleBlock B) [NeZero (B.size j.val)] :
    let x := C.leviProductEquiv B P hP hB g
    g ∈ (C.leviLevel P).subgroup ↔
      (∀ i : LeadingBlock B, x.1 i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i.val))
        C.coefficientIntegers) ∧
      C.middleBlockEquivContinuous B j x.2 ∈ (C.antidiagonalRank (B.size j.val)).K.subgroup := by
  dsimp only
  refine (C.mem_leviLevel_iff_product B P hP hB O hO g).trans ?_
  apply and_congr_right'
  let x := (C.leviProductEquiv B P hP hB g).2
  let Cj := C.antidiagonalRank (B.size j.val)
  let gj := C.middleBlockEquivContinuous B j x
  have hj : gj ∈ Cj.K.subgroup ↔ x.val.1 j ∈
      GeneralLinearGroup.integralSubgroup (Fin (B.size j.val)) C.coefficientIntegers := by
    rw [Cj.mem_K_iff_integral_linearMatrix]
    exact Iff.rfl
  change (∀ i : MiddleBlock B, x.val.1 i ∈ GeneralLinearGroup.integralSubgroup
    (Fin (B.size i.val)) C.coefficientIntegers) ∧ x.val.2 ∈ O.toSubmonoid.units ↔ gj ∈ Cj.K.subgroup
  exact ⟨fun h => hj.mpr (h.1 j), fun h => ⟨fun i => (Subsingleton.elim j i) ▸ hj.mp h,
    Cj.multiplier_mem_integral_units O hO h⟩⟩

/-- Without a middle block, the product level has the integral multiplier
units as a factor. -/
theorem mem_leviLevel_iff_product_multiplier (P : StandardLeviShape C.unitary)
    (hP : ∀ w, P.blocks w = B) (hB : B.reverse = B)
    (O : Subring S) (hO : ∀ s : S, HasCompactPowers s ↔ s ∈ O) (g : C.standardLevi P)
    (h : IsEmpty (MiddleBlock B)) :
    let x := C.leviProductEquiv B P hP hB g
    g ∈ (C.leviLevel P).subgroup ↔
      (∀ i : LeadingBlock B, x.1 i ∈ GeneralLinearGroup.integralSubgroup (Fin (B.size i.val))
        C.coefficientIntegers) ∧
      C.middleBlockEquivMultiplierContinuous B h x.2 ∈ O.toSubmonoid.units := by
  dsimp only
  refine (C.mem_leviLevel_iff_product B P hP hB O hO g).trans ?_
  exact and_congr_right' ⟨And.right, fun hμ => ⟨fun i => (h.false i).elim, hμ⟩⟩

end Langlands.BaseChange.Unitary.SimilitudeModel
