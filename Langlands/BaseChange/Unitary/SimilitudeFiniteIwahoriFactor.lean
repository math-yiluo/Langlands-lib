import Langlands.BaseChange.Unitary.SimilitudeIwahoriBorelFactor
import Langlands.BaseChange.Unitary.SimilitudeIwahoriReflection
import Langlands.BaseChange.Unitary.SimilitudeIwahoriOrders
import Langlands.Group.GL.UpperUnipotentFactorizationProof

/-! # Iwahori factorization along a finite permutation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear Matrix ValuativeRel
open GeneralLinear.BruhatNormalForm
open GeneralLinear.UpperUnipotentFactorization
open scoped WithZero

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

omit [NeZero n] in
private theorem mem_upperUnipotent_map_iff {R F : Type*} [CommRing R] [CommRing F]
    (f : R →+* F) (hf : Function.Injective f) (g : GL (Fin n) R) :
    Matrix.GeneralLinearGroup.map f g ∈ upperUnipotent n F ↔ g ∈ upperUnipotent n R := by
  simp only [mem_upperUnipotent_iff, Matrix.GeneralLinearGroup.map_apply]
  constructor
  · intro ⟨hzero, hone⟩
    exact ⟨fun i j h => hf (by simpa using hzero i j h), fun i => hf (by simpa using hone i)⟩
  · intro ⟨hzero, hone⟩
    exact ⟨fun i j h => by simp [hzero i j h], fun i => by simp [hone i]⟩

omit [NeZero n] in
private theorem exists_integral_permutation_factors {F : Type*} [Field F] [ValuativeRel F]
    (q : Equiv.Perm (Fin n)) {g : GL (Fin n) F} (hg : g ∈ upperUnipotent n F)
    (hi : g ∈ integralMatrices F n) :
    ∃ a : permutationUnipotentMinus n F q, ∃ b : permutationUnipotentPlus n F q,
      a.val ∈ integralMatrices F n ∧ b.val ∈ integralMatrices F n ∧ g = a.val * b.val := by
  obtain ⟨G, rfl⟩ := hi
  let R := (valuation F).integer
  let f : R →+* F := R.subtype
  let M : GL (Fin n) R →* GL (Fin n) F := Matrix.GeneralLinearGroup.map f
  have hG : G ∈ upperUnipotent n R := (mem_upperUnipotent_map_iff f Subtype.val_injective G).mp hg
  let p := factorMap n R q ⟨G⁻¹, inv_mem hG⟩
  let a := p.2⁻¹
  let b := p.1⁻¹
  have ha : M a.val ∈ permutationUnipotentMinus n F q := by
    obtain ⟨hu, hz⟩ := (mem_permutationUnipotentMinus_iff_entries n R q _).mp a.property
    refine (mem_permutationUnipotentMinus_iff_entries n F q _).mpr
      ⟨(mem_upperUnipotent_map_iff f Subtype.val_injective _).mpr hu, fun i j hij => ?_⟩
    change f (a.val.val i j) = 0
    rw [hz i j hij, map_zero]
  have hb : M b.val ∈ permutationUnipotentPlus n F q := by
    obtain ⟨hu, hz⟩ := (mem_permutationUnipotentPlus_iff_entries n R q _).mp b.property
    refine (mem_permutationUnipotentPlus_iff_entries n F q _).mpr
      ⟨(mem_upperUnipotent_map_iff f Subtype.val_injective _).mpr hu, fun i j hij => ?_⟩
    change f (b.val.val i j) = 0
    rw [hz i j hij, map_zero]
  refine ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨a.val, rfl⟩, ⟨b.val, rfl⟩, ?_⟩
  have he : p.1.val * p.2.val = G⁻¹ :=
    congrArg Subtype.val (mulMap_factorMap n R q ⟨G⁻¹, inv_mem hG⟩)
  have hgi : G = a.val * b.val := by
    simpa only [a, b, Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv] using (congrArg Inv.inv he).symm
  exact (congrArg M hgi).trans (map_mul M _ _)

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem twistPi_mem_permutationMinus {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) {a : ∀ w, GeneralLinear n (C.unitary.B w)}
    (ha : ∀ w, a w ∈ permutationUnipotentMinus n (C.unitary.B w) (σ w)) (w : C.unitary.W) :
    C.twistPi a w ∈ permutationUnipotentMinus n (C.unitary.B w) (σ w) := by
  have hu : a ∈ piUpper n C.unitary.B :=
    (Subgroup.mem_pi _).mpr fun v _ => (ha v).1
  have hl : C.permPi σ * a * (C.permPi σ)⁻¹ ∈ piLower n C.unitary.B :=
    (Subgroup.mem_pi _).mpr fun v _ => (ha v).2
  have h := (Subgroup.mem_pi _).mp (C.twistPi_mem_piLower hl) w trivial
  rw [map_mul, map_mul, map_inv, C.twistPi_permPi hσ] at h
  exact ⟨(Subgroup.mem_pi _).mp (C.twistPi_mem_piUpper hu) w trivial, h⟩

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem twistPi_mem_permutationPlus {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) {a : ∀ w, GeneralLinear n (C.unitary.B w)}
    (ha : ∀ w, a w ∈ permutationUnipotentPlus n (C.unitary.B w) (σ w)) (w : C.unitary.W) :
    C.twistPi a w ∈ permutationUnipotentPlus n (C.unitary.B w) (σ w) := by
  have hu : a ∈ piUpper n C.unitary.B :=
    (Subgroup.mem_pi _).mpr fun v _ => (ha v).1
  have hcu : C.permPi σ * a * (C.permPi σ)⁻¹ ∈ piUpper n C.unitary.B :=
    (Subgroup.mem_pi _).mpr fun v _ => (ha v).2
  have h := (Subgroup.mem_pi _).mp (C.twistPi_mem_piUpper hcu) w trivial
  rw [map_mul, map_mul, map_inv, C.twistPi_permPi hσ] at h
  exact ⟨(Subgroup.mem_pi _).mp (C.twistPi_mem_piUpper hu) w trivial, h⟩

private def ofTwistFixed (x : ∀ w, GeneralLinear n (C.unitary.B w)) (hx : C.twistPi x = x) :
    C.G :=
  ⟨(MulEquiv.piUnits.symm x, 1), C.mem_similitudes_of_twistPi (by
    rw [inv_one, map_one, map_one, one_mul]
    exact hx)⟩

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
private theorem toPi_ofTwistFixed (x : ∀ w, GeneralLinear n (C.unitary.B w)) (hx : C.twistPi x = x) :
    C.toPi (C.ofTwistFixed x hx) = x :=
  MulEquiv.apply_symm_apply MulEquiv.piUnits x

private theorem ofTwistFixed_mem_iwahori {x : ∀ w, GeneralLinear n (C.unitary.B w)}
    (hx : C.twistPi x = x) (hi : ∀ w, x w ∈ integralMatrices (C.unitary.B w) n)
    (hu : x ∈ piUpper n C.unitary.B) : C.ofTwistFixed x hx ∈ C.iwahori := by
  apply (C.mem_iwahori_iff_components _).mpr
  intro w
  rw [C.toPi_ofTwistFixed]
  refine ⟨hi w, fun i j hji => ?_⟩
  have hzero := ((mem_upperUnipotent_iff _ _ _).mp ((Subgroup.mem_pi _).mp hu w trivial)).1 i j hji
  change (x w).val i j = 0 at hzero
  rw [hzero, map_zero]
  exact zero_lt_one

/-- The left upper factor supported on the inverted entries of a permutation. -/
def finiteIwahoriRootPieces (σ : C.unitary.W → Equiv.Perm (Fin n)) : Set C.G :=
  {g | g ∈ C.iwahori ∧ g ∈ C.N ∧
    ∀ w, C.toPi g w ∈ permutationUnipotentMinus n (C.unitary.B w) (σ w)}

theorem finiteIwahori_factor_upper {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) {g : C.G} (hg : g ∈ C.iwahori) (hN : g ∈ C.N) :
    ∃ a ∈ C.finiteIwahoriRootPieces σ, ∃ b ∈ C.iwahori,
      (∀ w, C.toPi b w ∈ permutationUnipotentPlus n (C.unitary.B w) (σ w)) ∧ g = a * b := by
  classical
  have hi := (C.mem_iwahori_iff_components g).mp hg
  have hgU := (Subgroup.mem_pi _).mp ((C.mem_N_iff_toPi_mem_piUpper g).mp hN)
  choose A B hAi hBi hAB using fun w =>
    exists_integral_permutation_factors (σ w) (hgU w trivial) (hi w).1
  let a : ∀ w, GeneralLinear n (C.unitary.B w) := fun w => (A w).val
  let b : ∀ w, GeneralLinear n (C.unitary.B w) := fun w => (B w).val
  have ha (w : C.unitary.W) := (A w).property
  have hb (w : C.unitary.W) := (B w).property
  have htw : C.twistPi (C.toPi g) = C.toPi g := C.twistPi_toPi_of_mem_N hN
  have hmul : C.toPi g = a * b := funext hAB
  have hx : C.twistPi a = a ∧ C.twistPi b = b := by
    have hfixed (w : C.unitary.W) :
        C.twistPi a w = a w ∧ C.twistPi b w = b w := by
      have h := congrFun (show C.twistPi a * C.twistPi b = a * b by
        rw [← map_mul, ← hmul, htw]) w
      change C.twistPi a w * C.twistPi b w = a w * b w at h
      -- The uniqueness theorem has the plus factor first.
      have hrev : (C.twistPi b w)⁻¹ * (C.twistPi a w)⁻¹ = (b w)⁻¹ * (a w)⁻¹ := by
        simpa only [_root_.mul_inv_rev] using congrArg Inv.inv h
      let P : permutationUnipotentPlus n (C.unitary.B w) (σ w) ×
          permutationUnipotentMinus n (C.unitary.B w) (σ w) :=
        (⟨_, inv_mem (C.twistPi_mem_permutationPlus hσ hb w)⟩,
          ⟨_, inv_mem (C.twistPi_mem_permutationMinus hσ ha w)⟩)
      have hpair : P = ((B w)⁻¹, (A w)⁻¹) :=
        mulMap_injective n (C.unitary.B w) (σ w) (Subtype.ext hrev)
      exact ⟨inv_injective (congrArg (fun x => x.2.val) hpair),
        inv_injective (congrArg (fun x => x.1.val) hpair)⟩
    exact ⟨funext (fun w => (hfixed w).1), funext (fun w => (hfixed w).2)⟩
  let l := C.ofTwistFixed a hx.1
  let r := C.ofTwistFixed b hx.2
  have lau : a ∈ piUpper n C.unitary.B := (Subgroup.mem_pi _).mpr fun w _ => (ha w).1
  have lbu : b ∈ piUpper n C.unitary.B := (Subgroup.mem_pi _).mpr fun w _ => (hb w).1
  refine ⟨l, ⟨C.ofTwistFixed_mem_iwahori hx.1 hAi lau, ?_, ?_⟩,
    r, C.ofTwistFixed_mem_iwahori hx.2 hBi lbu, ?_, ?_⟩
  · rw [C.mem_N_iff_toPi_mem_piUpper, C.toPi_ofTwistFixed]
    exact lau
  · exact fun w => C.toPi_ofTwistFixed a hx.1 ▸ ha w
  · exact fun w => C.toPi_ofTwistFixed b hx.2 ▸ hb w
  · apply C.toPi_injective
    rw [map_mul, C.toPi_ofTwistFixed, C.toPi_ofTwistFixed]
    exact hmul

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem monomialPi_zero_exponent (π : Sˣ) (σ : C.unitary.W → Equiv.Perm (Fin n)) :
    C.monomialPi π σ 0 = C.permPi σ := by
  have h : (fun (w : C.unitary.W) (_ : Fin n) => C.componentUnit π w ^ (0 : ℤ)) = 1 := by
    funext w i
    exact zpow_zero _
  change C.permPi σ * C.piDiagonal (fun w _ => C.componentUnit π w ^ (0 : ℤ)) = C.permPi σ
  rw [h, map_one, mul_one]

theorem permElement_mul_self {σ : C.unitary.W → Equiv.Perm (Fin n)}
    (hσ : C.IsMirrorFamily σ) (hs : σ * σ = 1) :
    C.permElement hσ * C.permElement hσ = 1 := by
  apply C.toPi_injective
  rw [map_mul, map_one, C.toPi_permElement]
  funext w
  change permutation n _ (σ w) * permutation n _ (σ w) = 1
  rw [← map_mul, ← Pi.mul_apply, hs, Pi.one_apply, map_one]

theorem finiteIwahoriRootPieces_support {σ : C.unitary.W → Equiv.Perm (Fin n)}
    {g : C.G} (hg : g ∈ C.finiteIwahoriRootPieces σ) (w : C.unitary.W) {i j : Fin n}
    (hne : i ≠ j) (hnz : (C.toPi g w).val i j ≠ 0) : i < j ∧ σ w j < σ w i := by
  obtain ⟨hu, hz⟩ := (mem_permutationUnipotentMinus_iff_entries n _ (σ w) _).mp (hg.2.2 w)
  have hij := lt_of_le_of_ne (le_of_not_gt fun h => hnz (hu.1 h)) hne
  have hs := lt_of_le_of_ne (le_of_not_gt fun h => hnz (hz i j h)) ((σ w).injective.ne hne.symm)
  exact ⟨hij, hs⟩

section Uniformizer

variable (π : Sˣ) (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
  WithZero.exp (-1 : ℤ))
variable {σ : C.unitary.W → Equiv.Perm (Fin n)} (hσ : C.IsMirrorFamily σ)

include hπ in
theorem finiteIwahori_decomp (hs : σ * σ = 1) {g : C.G} (hg : g ∈ C.iwahori) :
    ∃ a ∈ C.finiteIwahoriRootPieces σ, ∃ r : C.G, g = a * r ∧
      (C.permElement hσ)⁻¹ * r * C.permElement hσ ∈ C.iwahori := by
  let s := C.permElement hσ
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right (C.permElement_mul_self hσ hs)
  have hsp : C.toPi s = C.monomialPi π σ 0 := by
    rw [C.monomialPi_zero_exponent, C.toPi_permElement]
  have hconj {x : C.G} (hx : x ∈ C.iwahori)
      (hzero : ∀ w i j, σ w j < σ w i → ¬ j < i → (C.toPi x w).val i j = 0) :
      s⁻¹ * x * s ∈ C.iwahori := by
    rw [show s⁻¹ * x * s = s * x * s⁻¹ by rw [hsinv]]
    apply (C.monomial_conj_mem_iwahori_iff π hπ hsp hx).mpr
    intro w i j
    have hbound := ((C.mem_iwahori_iff_bounds x).mp hx).1 w i j
    simp only [monomialOrder, Pi.zero_apply, add_zero, sub_zero]
    by_cases h : σ w j < σ w i
    · by_cases hji : j < i
      · simpa only [iwahoriOrder, ite_eq_left h, ite_eq_left hji] using hbound
      · simp [hzero w i j h hji]
    · refine hbound.trans (WithZero.exp_le_exp.mpr (neg_le_neg ?_))
      simp [iwahoriOrder, h, apply_ite]
  obtain ⟨u, hu, t, ht, l, hl, rfl⟩ := C.iwahori_factor_upper_first hg
  obtain ⟨a, ha, b, hb, hp, rfl⟩ := C.finiteIwahori_factor_upper hσ hu.1 hu.2
  have hb' : s⁻¹ * b * s ∈ C.iwahori := hconj hb fun w i j h _ =>
    ((mem_permutationUnipotentPlus_iff_entries n _ (σ w) _).mp (hp w)).2 i j h
  have ht' : s⁻¹ * t * s ∈ C.iwahori := hconj ht.1 fun w i j h _ =>
    (C.mem_T_iff_toPi t).mp ht.2 w (by
      intro he
      subst j
      exact (lt_irrefl _ h))
  have hl' : s⁻¹ * l * s ∈ C.iwahori := hconj hl.1 fun w i j h hji => by
    have hij := lt_of_le_of_ne (le_of_not_gt hji) (by
      intro he
      subst j
      exact (lt_irrefl _ h))
    exact ((mem_lowerUnipotent_iff n _ _).mp
      ((Subgroup.mem_pi _).mp ((C.mem_oppositeRadical_iff l).mp hl.2) w trivial)).1 i j hij
  refine ⟨a, ha, b * t * l, by simp only [mul_assoc], ?_⟩
  change s⁻¹ * (b * t * l) * s ∈ C.iwahori
  simpa only [mul_assoc, mul_inv_cancel_left] using mul_mem (mul_mem hb' ht') hl'

include hπ in
theorem finiteIwahoriRootPieces_monomial_conj {a g : C.G}
    {p : C.unitary.W → Equiv.Perm (Fin n)} {e : C.unitary.W → Fin n → ℤ}
    (ha : C.toPi a = C.monomialPi π p e) (hg : g ∈ C.finiteIwahoriRootPieces σ)
    (h : ∀ w i j, i < j → σ w j < σ w i → C.monomialOrder p e w i j ≤ 0) :
    a * g * a⁻¹ ∈ C.iwahori := by
  apply C.monomial_conj_mem_iwahori_of_support π hπ ha hg.1 (fun _ _ _ => 0)
  intro w i j hne hnz
  obtain ⟨hij, hs⟩ := C.finiteIwahoriRootPieces_support hg w hne hnz
  refine ⟨?_, (C.monomialOrder_le_iff_score_nonneg p e w _ i j).mp (h w i j hij hs)⟩
  simpa [iwahoriOrder, hij.not_gt] using ((C.mem_iwahori_iff_bounds g).mp hg.1).1 w i j

include hπ in
/-- The two-cell property and a uniform choice of order inequality on the
inversions suffice for a finite reflection. -/
theorem finiteIwahoriReflection_mem (hs : σ * σ = 1)
    (hcell : ∀ g ∈ C.finiteIwahoriRootPieces σ, C.HasIwahoriTwoCell (C.permElement hσ) g)
    (horder : ∀ p e, C.IsMirrorFamily p → C.IsMirrorExponent e →
      (∀ w i j, i < j → σ w j < σ w i → C.monomialOrder p e w i j ≤ 0) ∨
      ∀ w i j, i < j → σ w j < σ w i → C.monomialOrder p e w (σ w i) (σ w j) ≤ 0) :
    C.permElement hσ ∈ C.iwahoriReflections π := by
  have hsp : C.toPi (C.permElement hσ) = C.monomialPi π σ 0 := by
    rw [C.monomialPi_zero_exponent, C.toPi_permElement]
  refine C.mem_iwahoriReflections_of_rootPieces π
    ⟨σ, 0, hσ, fun _ _ => neg_zero.symm, hsp⟩ (C.permElement_mul_self hσ hs)
    (C.finiteIwahoriRootPieces σ) (fun k hk => C.finiteIwahori_decomp π hπ hσ hs hk) hcell ?_
  rintro a ⟨p, e, hp, he, ha⟩
  rcases horder p e hp he with h | h
  · exact Or.inl fun g hg => C.finiteIwahoriRootPieces_monomial_conj π hπ ha hg h
  · refine Or.inr fun g hg => C.finiteIwahoriRootPieces_monomial_conj π hπ
      (p := p * σ) (e := fun w i => e w (σ w i) + (0 : ℤ)) (by
        rw [map_mul, ha, hsp, C.monomialPi_mul]
        rfl) hg ?_
    intro w i j hij hji
    rw [C.monomialOrder_mul p σ e (fun _ _ => 0)]
    simpa using h w i j hij hji

end Uniformizer

end Langlands.BaseChange.Unitary.SimilitudeModel
