import Langlands.Stabilization.Descent.TripletMultiplicity

/-! # Index comparison for the two multiplicities in geometric descent -/

namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.Data Endoscopy.Parameter
open scoped Pointwise

namespace TripletMultiplicity

section Group

variable {G : Type*} [Group G] {T P B J Z : Subgroup G}

private theorem normalizesSup (h : T ≤ Subgroup.normalizer (P : Set _))
    (k : T ≤ Subgroup.normalizer (Z : Set _)) :
    T ≤ Subgroup.normalizer ((P ⊔ Z : Subgroup G) : Set _) :=
  (le_inf h k).trans (Subgroup.inf_normalizer_le_normalizer_sup _ _)

private theorem intersectProduct (h : Z ≤ T) (k : P ≤ Subgroup.normalizer (Z : Set _)) :
    T ⊓ (P ⊔ Z) = T ⊓ P ⊔ Z := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_inf, Subgroup.coe_mul_of_left_le_normalizer_right _ _ k,
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ (inf_le_right.trans k),
    Subgroup.inf_mul_assoc _ _ _ h]

private theorem productIntersect (h : P ≤ T) (k : P ≤ Subgroup.normalizer (Z : Set _)) :
    (P ⊔ Z) ⊓ T = P ⊔ Z ⊓ T := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (P : Set G) * ↑(Z ⊓ T) := by
      rw [Subgroup.mul_inf_assoc _ _ _ h, ← Subgroup.coe_mul_of_left_le_normalizer_right _ _ k]
      exact hx
    obtain ⟨p, hp, z, hz, rfl⟩ := hx'
    exact (P ⊔ Z ⊓ T).mul_mem (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hz)
  · exact sup_le (le_inf le_sup_left h) (le_inf (inf_le_left.trans le_sup_right) inf_le_right)

private theorem productIndex (h : T ≤ Subgroup.normalizer (P : Set _)) :
    P.relIndex (T ⊔ P) = P.relIndex T := by
  let := Subgroup.normal_subgroupOf_of_le_normalizer h
  let := Subgroup.normal_subgroupOf_sup_of_le_normalizer h
  exact Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient T P h).toEquiv.symm

private theorem indexStep (h : T ≤ Subgroup.normalizer (P : Set _)) (ht : T ≤ B) (hp : P ≤ B) :
    (T ⊔ P).relIndex B * (T ⊓ P).relIndex T = P.relIndex B := by
  rw [mul_comm, Subgroup.inf_relIndex_left, ← productIndex h,
    Subgroup.relIndex_mul_relIndex _ _ _ le_sup_right (sup_le ht hp)]

private theorem indexComparison (h : T ≤ Subgroup.normalizer (P : Set _))
    (ht : T ≤ B) (hp : P ≤ B) (hj : J ≤ T ⊓ P) :
    (T ⊔ P).relIndex B * J.relIndex T = P.relIndex B * J.relIndex (T ⊓ P) := by
  rw [← Subgroup.relIndex_mul_relIndex J (T ⊓ P) T hj inf_le_left,
    ← indexStep h ht hp]
  ac_rfl

variable {H M U N A : Subgroup G}

private theorem firstCount (ht : T ≤ B) (hp : P ≤ B) (hz : Z ≤ T)
    (hnp : B ≤ Subgroup.normalizer (P : Set _))
    (hnz : B ≤ Subgroup.normalizer (Z : Set _))
    (hnh : T ≤ Subgroup.normalizer (H : Set _))
    (hh : H ≤ T ⊓ P) (hi : Z ⊓ P ≤ H) :
    (T ⊔ P).relIndex B * (H ⊔ Z).relIndex T =
      (P ⊔ Z).relIndex B * H.relIndex (T ⊓ P) := by
  have hjoin : T ⊔ (P ⊔ Z) = T ⊔ P := by
    rw [← sup_assoc, sup_eq_left.mpr (hz.trans le_sup_left)]
  have hmeet : (H ⊔ Z) ⊓ (T ⊓ P) = H := by
    rw [productIntersect hh ((hh.trans inf_le_right).trans (hp.trans hnz))]
    exact sup_eq_left.mpr ((inf_le_inf_left Z inf_le_right).trans hi)
  have he : (H ⊔ Z).relIndex (T ⊓ (P ⊔ Z)) = H.relIndex (T ⊓ P) := by
    have hs : T ⊓ P ⊔ Z = T ⊓ P ⊔ (H ⊔ Z) := by
      rw [← sup_assoc, sup_eq_left.mpr hh]
    rw [intersectProduct hz (hp.trans hnz), hs,
        productIndex (inf_le_left.trans (normalizesSup hnh (ht.trans hnz))),
        ← Subgroup.inf_relIndex_right (H ⊔ Z) (T ⊓ P), hmeet]
  have hj : H ⊔ Z ≤ T ⊓ (P ⊔ Z) :=
    sup_le (le_inf (hh.trans inf_le_left) ((hh.trans inf_le_right).trans le_sup_left))
      (le_inf hz le_sup_right)
  have h := indexComparison (ht.trans (normalizesSup hnp hnz)) ht
    (sup_le hp (hz.trans ht)) hj
  rwa [hjoin, he] at h

private theorem secondCount (hm : M ≤ N) (hn : N ≤ Subgroup.normalizer (M : Set _))
    (ht : T ≤ N) (hr : T ⊓ M ≤ A) (hh : H ≤ T ⊓ M)
    (hu : U ≤ A) (hum : U ≤ M) (hz : Z ≤ T) (hzu : Z ≤ U)
    (hi : U ⊓ T ≤ H ⊔ Z) (hnh : A ≤ Subgroup.normalizer (H : Set _))
    (hnu : A ≤ Subgroup.normalizer (U : Set _)) :
    ((T ⊔ M).relIndex N * ((T ⊓ M) ⊔ U).relIndex A) * (H ⊔ Z).relIndex T =
      M.relIndex N * (H ⊔ U).relIndex A := by
  have hjoin : T ⊓ M ⊔ (H ⊔ U) = T ⊓ M ⊔ U := by
    rw [← sup_assoc, sup_eq_left.mpr hh]
  have hmeet : (T ⊓ M) ⊓ (H ⊔ U) = H ⊔ Z := by
    rw [inf_comm, productIntersect hh ((hh.trans hr).trans hnu)]
    exact le_antisymm (sup_le le_sup_left ((inf_le_inf_left U inf_le_left).trans hi))
      (sup_le_sup_left (le_inf hzu (le_inf hz (hzu.trans hum))) H)
  have e₁ := indexStep (ht.trans hn) ht hm
  have e₂ := indexStep (hr.trans (normalizesSup hnh hnu)) hr (sup_le (hh.trans hr) hu)
  rw [hjoin, hmeet] at e₂
  rw [← Subgroup.relIndex_mul_relIndex (H ⊔ Z) (T ⊓ M) T
    (sup_le hh (le_inf hz (hzu.trans hum))) inf_le_left, ← e₁, ← e₂]
  ac_rfl

end Group

section Datum

variable {W : Type*} [Group W] {L : TwistedMatrixLGroup W}

private theorem fixedCentral : fixedG L ≤ center L.toMatrixLGroup := by
  intro x hx
  refine ⟨hx.1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hx.2 (y, 1) hy)

private theorem normalizesFixed : L.dual ≤ Subgroup.normalizer (fixedG L : Set _) := by
  apply le_trans _ (Subgroup.centralizer_le_normalizer _)
  intro x hx
  exact Subgroup.mem_centralizer_iff.mpr fun z hz =>
    (Subgroup.mem_centralizer_iff.mp (fixedCentral hz).2 x hx).symm

private theorem twistCentral {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup) :
    L.twist * z * L.twist⁻¹ ∈ center L.toMatrixLGroup := by
  refine ⟨?_, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
  · have h := L.twist_conj (z, 1) hz.1
    change (L.twist * z * L.twist⁻¹, 1) ∈ L.group
    simpa only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul] using h
  · have hy' : L.twist⁻¹ * y * L.twist ∈ L.dual := by
      change (L.twist⁻¹ * y * L.twist, 1) ∈ L.group
      simpa only [Prod.mk_mul_mk, Prod.inv_mk, inv_one, one_mul] using L.twist_conj_inv (y, 1) hy
    have e := Subgroup.mem_centralizer_iff.mp hz.2 _ hy'
    calc
      _ = L.twist * (L.twist⁻¹ * y * L.twist * z) * L.twist⁻¹ := by group
      _ = _ := by rw [e]; group

variable [TopologicalSpace W] {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

private theorem fixedAut : fixedG L ≤ D.aut := by
  intro x hx
  have hx' := fixedCentral hx
  have hz := twistCentral ((center L.toMatrixLGroup).inv_mem hx')
  refine ⟨hx.1, Subgroup.conjAct_pointwise_smul_eq_self
    (Subgroup.centralizer_le_normalizer _ (Subgroup.centralizer_le D.le hx.2)),
    x * (L.twist * x⁻¹ * L.twist⁻¹), (center _).mul_mem hx' hz, ?_⟩
  have e := Subgroup.mem_centralizer_iff.mp hz.2 _ D.s_mem
  calc
    _ = x * ((D.s * L.twist⁻¹) * (L.twist * x⁻¹ * L.twist⁻¹)) * L.twist := by group
    _ = _ := by rw [e]; group

private theorem autNormalizes : D.aut ≤ Subgroup.normalizer (D.dual : Set _) :=
  (Subgroup.normal_subgroupOf_iff_le_normalizer D.dual_le_aut).mp inferInstance

end Datum

end TripletMultiplicity

open TripletMultiplicity

/-- The stabilizer index computation of MW VI.6.5 (4). -/
theorem tripletMultiplicity : TripletMultiplicityStatement := by
  intro W _ _ L R a b D E ι hι N T M H A Z U w w' n₁ n₂
    hm hn ht hD hth hr hh hz hzu hzp hut hbD hbE hw hw' d
  have h₁ : n₁ * d = barredAutOrder D * w' :=
    firstCount hD D.dual_le_aut hz (autNormalizes D)
      (fun _ hx => normalizesFixed hx.1) hth hh hzp
  have hbar : (H ⊔ U).relIndex A = barredAutOrder E := by
    dsimp only [H, U, A, barredAutOrder]
    rw [← Subgroup.map_sup, Subgroup.relIndex_map_map_of_injective _ _ hι]
  have h₂ : n₂ * d = w * barredAutOrder E := by
    rw [← hbar]
    have hhm : H ≤ M := Subgroup.map_mono E.dual_le
    have hum : U ≤ M := Subgroup.map_mono (show fixedG R ≤ R.dual from inf_le_left)
    have ham : A ≤ M := Subgroup.map_mono (show E.aut ≤ R.dual from fun _ hx => hx.1)
    exact secondCount hm hn ht hr (le_inf (hh.trans inf_le_left) hhm)
      (Subgroup.map_mono (fixedAut E)) hum hz hzu hut
      ((Subgroup.map_mono (autNormalizes E)).trans (Subgroup.le_normalizer_map ι))
      (ham.trans ((Subgroup.map_mono normalizesFixed).trans (Subgroup.le_normalizer_map ι)))
  have hd : d ≠ 0 := right_ne_zero_of_mul (h₁ ▸ mul_ne_zero hbD hw' : n₁ * d ≠ 0)
  refine ⟨left_ne_zero_of_mul (h₁ ▸ mul_ne_zero hbD hw' : n₁ * d ≠ 0),
    left_ne_zero_of_mul (h₂ ▸ mul_ne_zero hw hbE : n₂ * d ≠ 0), hd, h₁, h₂, ?_⟩
  apply Nat.mul_right_cancel (Nat.pos_of_ne_zero hd)
  calc
    _ = w * (n₁ * d) * barredAutOrder E := by ac_rfl
    _ = w' * (n₂ * d) * barredAutOrder D := by rw [h₁, h₂]; ac_rfl
    _ = _ := by ac_rfl

end Langlands.Stabilization.Descent
