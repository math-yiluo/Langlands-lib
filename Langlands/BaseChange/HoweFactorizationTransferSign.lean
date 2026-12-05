import Langlands.BaseChange.CyclicInductionSign
import Langlands.BaseChange.CyclicNormDeterminant
import Langlands.BaseChange.HoweFactorizationCompositumInvolution
import Langlands.BaseChange.HoweFactorizationResultantParity

/-! # The transfer sign under Howe factorization -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField JacquetLanglands ValuativeRel
open scoped IntermediateField

universe u v

private theorem orderOf_half_pow {G : Type*} [Group G] {σ : G} {k : ℕ}
    (h : orderOf σ = 2 * k) (hk : 0 < k) : orderOf (σ ^ k) = 2 := by
  have hdvd : k ∣ orderOf σ := h ▸ dvd_mul_left k 2
  rw [orderOf_pow_of_dvd hk.ne' hdvd, h, Nat.mul_div_cancel _ hk]

private theorem eq_of_orderOf_eq_two {G : Type*} [Group G] [Finite G] [IsCyclic G]
    {x y : G} (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  classical
  have h : Subgroup.zpowers x = Subgroup.zpowers y :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr (by rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy])
  have hxmem : x ∈ Subgroup.zpowers y := h ▸ Subgroup.mem_zpowers x
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp (mem_zpowers_iff_mem_range_orderOf.mp hxmem)
  have hjlt : j < 2 := hy ▸ Finset.mem_range.mp hj
  have hjne : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hjx
    rw [← hjx, orderOf_one] at hx
    contradiction
  have hjone : j = 1 := by omega
  simpa [hjone] using hjx.symm

private theorem sign_eq_of_modEq {s t : ℤ} (h : s ≡ t [ZMOD 2]) :
    (-1 : ℂ) ^ s = (-1 : ℂ) ^ t := by
  obtain ⟨j, hj⟩ := h.dvd
  have ht : t = s + 2 * j := by omega
  have he : Even (2 * j) := ⟨j, two_mul j⟩
  rw [ht, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), he.neg_one_zpow, mul_one]

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
  [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
  [FiniteDimensional F.Carrier K.Carrier]

private local instance (L : IntermediateField F.Carrier K.Carrier) :
    FiniteDimensional (Padic p) L := FiniteDimensional.trans (Padic p) F.Carrier L

private abbrev intermediatePadicField (L : IntermediateField F.Carrier K.Carrier) :
    PadicField p where
  Carrier := L

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance (L : IntermediateField F.Carrier K.Carrier) : TopologicalSpace L :=
  (intermediatePadicField F K L).canonicalTopologicalData.topology
private local instance (L : IntermediateField F.Carrier K.Carrier) : ValuativeRel L :=
  (intermediatePadicField F K L).canonicalTopologicalData.valuativeRel
private local instance (L : IntermediateField F.Carrier K.Carrier) : IsNonarchimedeanLocalField L :=
  (intermediatePadicField F K L).canonicalTopologicalData.localField

private local instance (E D : IntermediateField F.Carrier K.Carrier) : Algebra D ↥(E ⊔ D) :=
  (inclusion le_sup_right).toAlgebra

private local instance (E D : IntermediateField F.Carrier K.Carrier) : IsScalarTower (Padic p) D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) : IsScalarTower F.Carrier D ↥(E ⊔ D) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private local instance (E D : IntermediateField F.Carrier K.Carrier) : FiniteDimensional D ↥(E ⊔ D) :=
  FiniteDimensional.right (Padic p) D ↥(E ⊔ D)

/-- In the Howe factorization `γ = δa`, the Henniart–Herb sign changes by
`(-1)^((r-1)m ord_D(δ))`, for arbitrary cyclic generators of the two extensions. -/
def HoweFactorizationTransferSignStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (K : PadicField.{v} p)
    [Algebra F.Carrier K.Carrier] [IsScalarTower (Padic p) F.Carrier K.Carrier]
    [FiniteDimensional F.Carrier K.Carrier]
    (E : IntermediateField F.Carrier K.Carrier) (γ δ : K.Carrierˣ)
    (y : (subfieldIntegers F.Carrier K.Carrier)ˣ) (N : ℕ) (c : F.Carrier),
    F.canonicalTopologicalData.ramificationIndex =
      (intermediatePadicField F K E).canonicalTopologicalData.ramificationIndex →
    (y : subfieldIntegers F.Carrier K.Carrier) - 1 ∈ subfieldMaximalIdeal F.Carrier K.Carrier →
    (γ : K.Carrier) = (δ : K.Carrier) * ((y : subfieldIntegers F.Carrier K.Carrier) : K.Carrier) →
    F.Carrier⟮(γ : K.Carrier)⟯ = ⊤ → IsUnit (N : 𝒪[F.Carrier]) →
    (δ : K.Carrier) ^ N = algebraMap F.Carrier K.Carrier c →
    let D := F.Carrier⟮(δ : K.Carrier)⟯
    let M := E ⊔ D
    let a := Units.map (subfieldIntegers F.Carrier K.Carrier).val.toMonoidHom y
    let d := (intermediatePadicField F K D).canonicalTopologicalData.ord
      (⟨(δ : K.Carrier), mem_adjoin_simple_self F.Carrier (δ : K.Carrier)⟩ : D)
    ∀ (r m r' m' : ℕ) (b : Module.Basis (Fin r) F.Carrier E)
      (k : Module.Basis (Fin m) E K.Carrier)
      (b' : Module.Basis (Fin r') D M) (k' : Module.Basis (Fin m') M K.Carrier)
      (σ : Gal(E/F.Carrier)) (τ : Gal(M/D)),
    IsCyclicAlgebra σ r → IsCyclicAlgebra τ r' →
    ∀ (κ : F.Carrierˣ →* Circle) (κ' : Dˣ →* Circle),
    κ.ker = LocalClassField.normSubgroup F.Carrier E →
    κ'.ker = LocalClassField.normSubgroup D M →
    ∀ (e : E) (e' : M),
    LocalField.residueNormalizedAbsoluteValue E e = 1 →
    LocalField.residueNormalizedAbsoluteValue M e' = 1 →
    σ e = (-1) ^ (m * (r - 1)) * e →
    τ e' = (-1) ^ (m' * (r' - 1)) * e' →
    IsRegularSemisimple (restrictionEmbedding b m (multiplicationMatrix k γ)) →
    IsRegularSemisimple (restrictionEmbedding b' m' (multiplicationMatrix k' a)) →
    inductionTransferFactorTwo κ σ r e (multiplicationMatrix k γ) =
      (-1 : ℂ) ^ (((r : ℤ) - 1) * (m : ℤ) * d) *
        inductionTransferFactorTwo κ' τ r' e' (multiplicationMatrix k' a)

set_option maxHeartbeats 1500000 in
/-- Proof of `HoweFactorizationTransferSignStatement`. -/
theorem howeFactorizationTransferSign : HoweFactorizationTransferSignStatement.{u, v} := by
  intro p _ F K _ _ _ E γ δ y N c he hy hγ hgen hN hδ D M a d r m r' m' b k b' k' σ τ
    hσ hτ κ κ' hκ hκ' e e' heunit he'unit heeig he'eig hreg hreg'
  let EP := intermediatePadicField F K E
  let DP := intermediatePadicField F K D
  let MP := intermediatePadicField F K M
  let : IsGalois F.Carrier E := hσ.isGalois
  have hram := howeCompositum_ramificationIndex_eq F K E D he
  have hSign := cyclicInductionSign p F EP he r m b σ hσ κ hκ e heunit heeig _ hreg
  have hSign' := cyclicInductionSign p DP MP hram r' m' b' τ hτ κ' hκ' e' he'unit he'eig _ hreg'
  rcases Nat.even_or_odd r with heven | ⟨j, hj⟩
  · obtain ⟨j, hj⟩ := even_iff_exists_two_mul.mp heven
    have hpos : 0 < j := by have := hσ.pos; omega
    have hhalf := orderOf_half_pow (hσ.2.2.2.1.trans hj) hpos
    have hhalf_ne : σ ^ j ≠ 1 := by
      intro h
      rw [h, orderOf_one] at hhalf
      contradiction
    have hjz : (r : ℤ) = 2 * (j : ℤ) := by exact_mod_cast hj
    have hscale : ((r : ℤ) - 1) * (m : ℤ) * d ≡ (m : ℤ) * d [ZMOD 2] := by
      have h : (r : ℤ) - 1 ≡ 1 [ZMOD 2] := Int.modEq_iff_dvd.mpr ⟨1 - (j : ℤ), by omega⟩
      simpa only [one_mul] using (h.mul_right (m : ℤ)).mul_right d
    have hinv := howeFactorizationCompositumInvolution p F K E D he (σ ^ j) hhalf
    have hparity := howeFactorizationResultantParity p F K E k (σ ^ j) γ δ y N c
      he hy hγ hgen hN hδ hhalf_ne
    rw [hSign.2 j hj]
    rcases Nat.even_or_odd r' with heven' | ⟨j', hj'⟩
    · obtain ⟨j', hj'⟩ := even_iff_exists_two_mul.mp heven'
      obtain ⟨hoddRes, θ, hθ, hoθ⟩ := hinv.2 (hτ.2.1.symm ▸ heven')
      have hpos' : 0 < j' := by have := hτ.pos; omega
      have hhalf' := orderOf_half_pow (hτ.2.2.2.1.trans hj') hpos'
      let : IsGalois D M := hτ.isGalois
      let : IsCyclic Gal(M/D) := isCyclic_of_orderOf_eq_card τ (by
        rw [IsGalois.card_aut_eq_finrank, hτ.2.1, hτ.2.2.2.1])
      have hrestrict : howeCompositumRestriction E D (τ ^ j') = σ ^ j := by
        rw [eq_of_orderOf_eq_two hhalf' hoθ, hθ]
      let τF := (τ ^ j').restrictScalars F.Carrier
      have hcomm (x : E) :
          τF (inclusion le_sup_left x) = inclusion le_sup_left ((σ ^ j) x) := by
        rw [← hrestrict, howeCompositumRestriction_commutes E D]
        rfl
      have hfix (x : M) (hx : (x : K.Carrier) ∈ D) : τF x = x := by
        let w : D := ⟨x, hx⟩
        have hw : algebraMap D M w = x := Subtype.ext rfl
        rw [← hw]
        exact (τ ^ j').commutes w
      have haM : M⟮(a : K.Carrier)⟯ = ⊤ := by
        apply IntermediateField.restrictScalars_injective F.Carrier
        have hle : F.Carrier⟮(γ : K.Carrier)⟯ ≤
            M⟮(a : K.Carrier)⟯.restrictScalars F.Carrier := by
          apply IntermediateField.adjoin_simple_le_iff.mpr
          change (γ : K.Carrier) ∈ M⟮(a : K.Carrier)⟯
          rw [hγ]
          exact mul_mem (M⟮(a : K.Carrier)⟯.algebraMap_mem
            ⟨δ, (le_sup_right : D ≤ M) (mem_adjoin_simple_self F.Carrier (δ : K.Carrier))⟩)
            (mem_adjoin_simple_self M (a : K.Carrier))
        rw [hgen] at hle
        exact top_unique hle
      have hs := (hparity.2 hoddRes τF hcomm hfix).trans (hscale.symm.add_right _)
      rw [hSign'.2 j' hj', charpolyResultant_multiplicationMatrix k' (τ ^ j') a haM,
        ← zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
      exact sign_eq_of_modEq hs
    · have hmove := hinv.1 (hτ.2.1.symm ▸ (show Odd r' from ⟨j', hj'⟩))
      rw [hSign'.1 j' hj', mul_one]
      exact sign_eq_of_modEq ((hparity.1 hmove).trans hscale.symm)
  · have hdiv : r' ∣ r := by
      rw [← hτ.2.1, ← hσ.2.1, (howeFactorizationCompositumArithmetic p F K E D he).1]
      exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)
    have hodd' : Odd r' := Nat.not_even_iff_odd.mp fun h =>
      (Nat.not_even_iff_odd.mpr ⟨j, hj⟩) (h.trans_dvd hdiv)
    obtain ⟨j', hj'⟩ := hodd'
    have hjz : (r : ℤ) = 2 * (j : ℤ) + 1 := by exact_mod_cast hj
    have hEven : Even ((r : ℤ) - 1) := ⟨j, by omega⟩
    rw [hSign.1 j hj, hSign'.1 j' hj', ((hEven.mul_right (m : ℤ)).mul_right d).neg_one_zpow, mul_one]

end Langlands.BaseChange
