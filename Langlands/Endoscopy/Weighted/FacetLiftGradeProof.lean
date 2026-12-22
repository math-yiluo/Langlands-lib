import Langlands.Endoscopy.Weighted.FacetDescent
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Endoscopy.Weighted.TameEquivarianceProof
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Rational lifts of simultaneous fixed Lie residues -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open IsLocalRing
open Langlands.LocalField Langlands.LocalGalois Langlands.LocalGalois.Separable Henniart.Laumon

universe i x y r u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Graded

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A}

/-- A power of a chosen root of the uniformizer, rewritten through a root of
larger tame index. -/
theorem TameFrame.power_eq_root_zpow_num_mul (B : TameFrame A) (r : ℚ) (hr : ¬ ringChar k ∣ r.den)
    (m : TameIndex (ringChar k)) (hm : r.den ∣ m.val) :
    B.power r hr = B.root m ^ (r.num * ((m.val / r.den : ℕ) : ℤ)) := by
  unfold TameFrame.power
  rw [← B.compatible (tameDen r hr) m hm, mul_comm, zpow_mul, zpow_natCast]
  rfl

omit [Finite k] in
private theorem num_mul_div_den (q : ℚ) {m : ℕ} (hm : q.den ∣ m) :
    ((q.num * ((m / q.den : ℕ) : ℤ) : ℤ) : ℚ) = q * m := by
  obtain ⟨c, rfl⟩ := hm
  rw [Nat.mul_div_cancel_left c q.den_pos, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
    ← mul_assoc, Rat.mul_den_eq_num]

/-- The chosen powers of the roots of the uniformizer are multiplicative in the
exponent. -/
theorem TameFrame.power_add_of_tame_sum (B : TameFrame A) {r s : ℚ} (hr : ¬ ringChar k ∣ r.den)
    (hs : ¬ ringChar k ∣ s.den) (hrs : ¬ ringChar k ∣ (r + s).den) :
    B.power (r + s) hrs = B.power r hr * B.power s hs := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let m : TameIndex (ringChar k) := ⟨r.den * s.den, Nat.mul_pos r.den_pos s.den_pos,
    fun h => (hp.dvd_mul.mp h).elim hr hs⟩
  have hm : (r + s).den ∣ m.val := Rat.add_den_dvd r s
  rw [B.power_eq_root_zpow_num_mul r hr m (Dvd.intro _ rfl), B.power_eq_root_zpow_num_mul s hs m (Dvd.intro_left _ rfl),
    B.power_eq_root_zpow_num_mul (r + s) hrs m hm, ← zpow_add₀ (B.tameRoot_ne_zero m)]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, num_mul_div_den _ hm, num_mul_div_den _ (Dvd.intro _ rfl),
    num_mul_div_den _ (Dvd.intro_left _ rfl), add_mul]

namespace TameGrading

variable (P : TameGrading B)

theorem mul_mem_piece {r s : ℚ} {x y : B.tameField} (hx : x ∈ P.graded.piece r)
    (hy : y ∈ P.graded.piece s) : x * y ∈ P.graded.piece (r + s) := by
  rw [P.graded.mem_piece] at hx hy ⊢
  rw [P.graded.val.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

/-- The product of two filtration pieces, as a map of sets. -/
def mulPiece {r s : ℚ} (x : P.graded.piece r) (y : P.graded.piece s) :
    P.graded.piece (r + s) :=
  ⟨x.val * y.val, P.mul_mem_piece x.property y.property⟩

private theorem reduce_mul_of_untame {r s : ℚ} (hr : ringChar k ∣ r.den)
    (x : P.graded.piece r) (y : P.graded.piece s) :
    P.graded.reduce (r + s) (P.mulPiece x y) = 0 := by
  rw [P.graded.ker_reduce]
  have hx : (r : WithTop ℚ) < P.graded.val x.val :=
    (P.graded.ker_reduce r x).mp (P.reduce_of_untame r hr x)
  have hy : (s : WithTop ℚ) ≤ P.graded.val y.val := (P.graded.mem_piece _ _).mp y.property
  change ((r + s : ℚ) : WithTop ℚ) < P.graded.val (x.val * y.val)
  rw [P.graded.val.map_mul, WithTop.coe_add]
  exact lt_of_lt_of_le (WithTop.add_lt_add_right WithTop.coe_ne_top hx) (add_le_add le_rfl hy)

/-- Graded reduction is multiplicative. -/
theorem reduce_mulPiece {r s : ℚ} (x : P.graded.piece r) (y : P.graded.piece s) :
    P.graded.reduce (r + s) (P.mulPiece x y) =
      P.graded.reduce r x * P.graded.reduce s y := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  by_cases hr : ringChar k ∣ r.den
  · rw [P.reduce_mul_of_untame hr, P.reduce_of_untame r hr, zero_mul]
  by_cases hs : ringChar k ∣ s.den
  · have h := P.reduce_mul_of_untame hs y x
    rw [P.reduce_of_untame s hs, mul_zero, P.graded.ker_reduce]
    rw [P.graded.ker_reduce] at h
    change ((r + s : ℚ) : WithTop ℚ) < P.graded.val (x.val * y.val)
    rw [mul_comm, add_comm]
    exact h
  have hrs : ¬ ringChar k ∣ (r + s).den := fun h =>
    (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd r s))).elim hr hs
  obtain ⟨hx, ex⟩ := P.reduce_eq r hr x
  obtain ⟨hy, ey⟩ := P.reduce_eq s hs y
  obtain ⟨hxy, exy⟩ := P.reduce_eq (r + s) hrs (P.mulPiece x y)
  let φ : AlgebraicClosure k →+* ResidueField (sepClosureIntegers F) :=
    (fixedFieldResidueInclusion F).comp B.residue.symm.toRingHom
  apply φ.injective
  change fixedFieldResidueInclusion F (B.residue.symm _) =
    fixedFieldResidueInclusion F (B.residue.symm _)
  rw [map_mul, map_mul, ← ex, ← ey, ← exy, ← map_mul]
  congr 1
  apply Subtype.ext
  change (x.val.val * y.val.val) / B.power (r + s) hrs =
    x.val.val / B.power r hr * (y.val.val / B.power s hs)
  rw [B.power_add_of_tame_sum hr hs hrs, mul_div_mul_comm]

end TameGrading

end Graded

section Inertia

/-- An inverse of `p` modulo a tame index. -/
def tameCharInv (p : ℕ) (e : TameIndex p) : ℕ := ((p : ZMod e.val)⁻¹).val

theorem tameCharInv_modEq {p : ℕ} (hp : p.Prime) (e : TameIndex p) :
    p * tameCharInv p e ≡ 1 [MOD e.val] := by
  have : NeZero e.val := ⟨e.prop.1.ne'⟩
  have hcop : Nat.Coprime p e.val := (Nat.Prime.coprime_iff_not_dvd hp).mpr e.prop.2
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, tameCharInv,
    ZMod.natCast_zmod_val]
  exact ZMod.coe_mul_inv_eq_one _ hcop

theorem pow_eq_pow_of_modEq_of_pow_eq_one {M : Type*} [Monoid M] {x : M} {e n m : ℕ}
    (hx : x ^ e = 1) (h : n ≡ m [MOD e]) : x ^ n = x ^ m := by
  rw [← Nat.mod_add_div n e, ← Nat.mod_add_div m e, pow_add, pow_add, pow_mul, pow_mul, hx,
    one_pow, one_pow, show n % e = m % e from h]

theorem tameCharInv_modEq_of_dvd {p : ℕ} (hp : p.Prime) {e m : TameIndex p}
    (h : e.val ∣ m.val) : tameCharInv p m ≡ tameCharInv p e [MOD e.val] := by
  have hcop : Nat.gcd e.val p = 1 :=
    Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr e.prop.2)
  apply Nat.ModEq.cancel_left_of_coprime hcop
  exact ((tameCharInv_modEq hp m).of_dvd h).trans (tameCharInv_modEq hp e).symm

/-- The `p`-th root of a compatible system of roots of unity of order prime to `p`. -/
def tameRootsCharRoot {L : Type*} [Field L] {p : ℕ} (hp : p.Prime) (z : TameIndex p → L)
    (hz : ∀ e, z e ^ e.val = 1)
    (hc : ∀ e m : TameIndex p, e.val ∣ m.val → z m ^ (m.val / e.val) = z e) :
    TameRoots L p :=
  mkTameRoots (fun e => z e ^ tameCharInv p e)
    (fun e => by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow])
    (fun e m h => by
      rw [← pow_mul, mul_comm, pow_mul, hc e m h]
      exact pow_eq_pow_of_modEq_of_pow_eq_one (hz e) (tameCharInv_modEq_of_dvd hp h))

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- An inertia automorphism moves the powers of a chosen root by the powers of
its ratio. -/
theorem TameFrame.pow_apply_root_of_mem_inertia (B : TameFrame A) {h : Gal(Ω/F)}
    (hh : h ∈ separableInertia F) (e : TameIndex (ringChar k)) (n : ℕ) :
    (h ^ n) (B.root e) = ((B.galRootRatio h e : U) : Ω) ^ n * B.root e := by
  rw [← fixingSubgroup_inertiaFixedField] at hh
  have hfix : h ((B.galRootRatio h e : U) : Ω) = ((B.galRootRatio h e : U) : Ω) :=
    (mem_fixingSubgroup_iff Gal(Ω/F)).mp hh _ (B.galRootRatio h e).val.property
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, AlgEquiv.one_apply]
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hfix, B.apply_root_eq_mul h e,
      pow_succ, mul_assoc]

/-- Every inertia automorphism has a `p`-th root in the inertia group, up to the
fixing group of the tame field. -/
theorem TameFrame.exists_inertia_charRoot (B : TameFrame A) (g : Gal(Ω/F))
    (hg : g ∈ separableInertia F) :
    ∃ h ∈ separableInertia F, g⁻¹ * h ^ ringChar k ∈ B.tameField.fixingSubgroup := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have := B.normal_tameField
  let z : TameIndex (ringChar k) → AlgebraicClosure k :=
    fun e => B.residue (IsLocalRing.residue O (B.galRootRatio g e))
  have hz : ∀ e, z e ^ e.val = 1 := fun e => by
    simp only [z]
    rw [← map_pow, ← map_pow, B.galRootRatio_pow, map_one, map_one]
  have hc : ∀ e m : TameIndex (ringChar k), e.val ∣ m.val → z m ^ (m.val / e.val) = z e :=
    fun e m h => by
      simp only [z]
      rw [← map_pow, ← map_pow, B.galRootRatio_pow_div g h]
  let τ : TameOperator k := ⟨1, tameRootsCharRoot hp z hz hc⟩
  obtain ⟨σ, hσ⟩ := B.exists_realizes τ
  let h := σ.liftNormal Ω
  have hσh : ∀ x : B.tameField, ((σ x : B.tameField) : Ω) = h x :=
    fun x => (AlgEquiv.liftNormal_commutes σ Ω x).symm
  obtain ⟨h₁, h₂⟩ := (B.realizes_iff τ σ h hσh).mp hσ
  have hh : h ∈ separableInertia F := (B.residueAut_eq_one_iff h).mp h₁
  refine ⟨h, hh, ?_⟩
  rw [B.mem_fixingSubgroup_tameField]
  refine ⟨?_, fun e => ?_⟩
  · rw [fixingSubgroup_inertiaFixedField]
    exact mul_mem (inv_mem hg) (pow_mem hh _)
  have hr : B.galRootRatio h e ^ ringChar k = B.galRootRatio g e := by
    apply B.eq_of_residue_eq (e := e)
    · rw [← pow_mul, mul_comm, pow_mul, B.galRootRatio_pow, one_pow]
    · exact B.galRootRatio_pow g e
    · rw [map_pow, map_pow, h₂ e]
      change (z e ^ tameCharInv (ringChar k) e) ^ ringChar k = z e
      rw [← pow_mul, mul_comm]
      exact (pow_eq_pow_of_modEq_of_pow_eq_one (hz e) (tameCharInv_modEq hp e)).trans (pow_one _)
  rw [AlgEquiv.mul_apply, B.pow_apply_root_of_mem_inertia hh e, ← IntermediateField.coe_pow,
    ← SubmonoidClass.coe_pow, hr, ← B.apply_root_eq_mul g e, ← AlgEquiv.mul_apply,
    inv_mul_cancel, AlgEquiv.one_apply]

/-- The image of inertia in a finite quotient of the absolute Galois group
through which the tame field is seen has order prime to the residue
characteristic. -/
theorem TameFrame.not_dvd_card_inertia_map (B : TameFrame A) (N : Subgroup Gal(Ω/F))
    [N.Normal] [N.FiniteIndex] (hN : B.tameField.fixingSubgroup ≤ N) :
    ¬ ringChar k ∣ Nat.card ((separableInertia F).map (QuotientGroup.mk' N)) := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  have := Fact.mk hp
  set J := (separableInertia F).map (QuotientGroup.mk' N)
  have : Finite (Gal(Ω/F) ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  intro hdvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := J) (ringChar k) hdvd
  have hsurj : Function.Surjective (fun y : J => y ^ ringChar k) := by
    rintro ⟨_, g, hg, rfl⟩
    obtain ⟨h, hh, hgh⟩ := B.exists_inertia_charRoot g hg
    refine ⟨⟨QuotientGroup.mk' N h, h, hh, rfl⟩, Subtype.ext ?_⟩
    change QuotientGroup.mk' N h ^ ringChar k = QuotientGroup.mk' N g
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, eq_comm, QuotientGroup.eq]
    exact hN hgh
  have hinj := Finite.injective_iff_surjective.mpr hsurj
  have h1 : x = 1 := hinj (by
    change x ^ ringChar k = 1 ^ ringChar k
    rw [← hx, pow_orderOf_eq_one, one_pow])
  rw [h1, orderOf_one] at hx
  exact hp.one_lt.ne hx

end Inertia

section Average

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "κ" => ResidueField (baseIntegers F)
local notation "κ'" => ResidueField (extensionIntegers F Ω)

private local instance avgNormedField : NontriviallyNormedField F := localNormedField F
private local instance avgUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
private local instance avgComplete : CompleteSpace F := localNormedField_complete F
private local instance avgResidueFinite : Finite (ResidueField (baseIntegers F)) :=
  localResidue_finite F

private theorem residue_isGalois : IsGalois κ κ' := by
  have : IsAlgClosure κ κ' := SepClosed.residue_isAlgClosure F Ω
  have : Algebra.IsAlgebraic κ κ' := IsAlgClosure.isAlgebraic
  have : Normal κ κ' := IsAlgClosure.normal κ κ'
  have : Algebra.IsSeparable κ κ' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact {}

/-- The residue action of `B` on an element transported from the residue field
of the separable closure. -/
theorem TameFrame.residueAut_extensionIntegersResidue (B : TameFrame A) (g : Gal(Ω/F))
    (y : κ') :
    B.residueAut g (B.extensionIntegersResidue y) =
      B.extensionIntegersResidue (residueHom F Ω g y) := by
  change B.extensionIntegersResidue (residueHom F Ω g
    (B.extensionIntegersResidue.symm (B.extensionIntegersResidue y))) = _
  rw [RingEquiv.symm_apply_apply]

/-- Dedekind independence: if the kernel of an action of a finite group by field
automorphisms has order invertible in the field, some element has orbit sum `1`. -/
theorem exists_sum_algEquiv_eq_one {G K L : Type*} [Group G] [Fintype G] [Field K] [Field L]
    [Algebra K L] (ψ : G →* (L ≃ₐ[K] L)) (h : ((Nat.card ψ.ker : ℕ) : L) ≠ 0) :
    ∃ c : L, ∑ q, ψ q c = 1 := by
  classical
  let S : L → L := fun c => ∑ q, ψ q c
  have hS : ∃ c, S c ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    let m : G → (L →* L) := fun q => (ψ q).toRingEquiv.toMonoidHom
    have hm : ∀ q, m q = m 1 ↔ ψ q = 1 := by
      intro q
      constructor
      · intro hq
        apply AlgEquiv.ext
        intro x
        have := DFunLike.congr_fun hq x
        simpa [m] using this
      · intro hq
        change (ψ q).toRingEquiv.toMonoidHom = (ψ 1).toRingEquiv.toMonoidHom
        rw [hq, map_one]
    let t := Finset.univ.image m
    have hsum : ∑ f ∈ t, ((Finset.univ.filter fun q => m q = f).card : L) • (f : L → L) = 0 := by
      funext c
      rw [Finset.sum_apply, Pi.zero_apply, ← hall c]
      change _ = ∑ q, ψ q c
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := t) (g := m)
        (fun q _ => Finset.mem_image_of_mem m (Finset.mem_univ q)) (fun q => ψ q c)]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_congr rfl (fun q hq => show ψ q c = f c by
          rw [← (Finset.mem_filter.mp hq).2]; rfl),
        Finset.sum_const, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    have h1 := linearIndependent_iff'.mp (linearIndependent_monoidHom L L) t _ hsum (m 1)
      (Finset.mem_image_of_mem m (Finset.mem_univ 1))
    have hc : (Finset.univ.filter fun q => m q = m 1).card = Nat.card ψ.ker := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun q => (hm q).trans MonoidHom.mem_ker.symm)
    rw [hc] at h1
    exact h h1
  obtain ⟨c₀, hc₀⟩ := hS
  have hSinv : ∀ q' c, ψ q' (S c) = S c := by
    intro q' c
    change ψ q' (∑ q, ψ q c) = ∑ q, ψ q c
    rw [map_sum]
    have h : ∀ q, ψ q' (ψ q c) = ψ (q' * q) c := fun q => by rw [map_mul, AlgEquiv.mul_apply]
    simp only [h]
    exact Fintype.sum_equiv (Equiv.mulLeft q') _ _ (fun q => rfl)
  refine ⟨c₀ * (S c₀)⁻¹, ?_⟩
  have h : ∀ q, ψ q (c₀ * (S c₀)⁻¹) = ψ q c₀ * (S c₀)⁻¹ := fun q => by
    rw [map_mul, map_inv₀, hSinv q c₀]
  simp only [h]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ hc₀

/-- A residue scalar, fixed by an open normal subgroup through which the tame
field is seen, whose residue conjugates over the finite quotient add up to `1`. -/
theorem TameFrame.exists_residueAut_average (B : TameFrame A) (N : Subgroup Gal(Ω/F))
    [N.Normal] [N.FiniteIndex] [Fintype (Gal(Ω/F) ⧸ N)] (hNo : IsOpen (N : Set Gal(Ω/F)))
    (hN : B.tameField.fixingSubgroup ≤ N) :
    ∃ c : AlgebraicClosure k, (∀ n ∈ N, B.residueAut n c = c) ∧
      ∑ q : Gal(Ω/F) ⧸ N, B.residueAut (Quotient.out q) c = 1 := by
  classical
  have := residue_isGalois (F := F)
  let ρ := residueHom F Ω
  let H : Subgroup Gal(κ'/κ) := N.map ρ
  have hHo : IsOpen (H : Set Gal(κ'/κ)) := by
    rw [Subgroup.coe_map]
    exact residueHom_isOpenMap F Ω _ hNo
  have hHc : IsClosed (H : Set Gal(κ'/κ)) := Subgroup.isClosed_of_isOpen H hHo
  let l : IntermediateField κ κ' := IntermediateField.fixedField H
  have hfix : l.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, hHc⟩
  have hfin : FiniteDimensional κ l := (InfiniteGalois.isOpen_iff_finite l).mp (by
    change IsOpen (l.fixingSubgroup : Set Gal(κ'/κ))
    rw [hfix]
    exact hHo)
  have hHn : H.Normal := Subgroup.Normal.map ‹N.Normal› ρ (residueHom_surjective F Ω)
  have : IsGalois κ l := (InfiniteGalois.normal_iff_isGalois l).mp (hfix ▸ hHn)
  have hmemH : ∀ n ∈ N, ∀ x : l, ρ n (x : κ') = x := fun n hn x =>
    (IntermediateField.mem_fixedField_iff H _).mp x.property (ρ n) (Subgroup.mem_map_of_mem ρ hn)
  let ψ : Gal(Ω/F) ⧸ N →* (l ≃ₐ[κ] l) := QuotientGroup.lift N
    ((AlgEquiv.restrictNormalHom l).comp ρ) (fun n hn => by
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      change ((ρ n).restrictNormal l x : κ') = x
      rw [AlgEquiv.restrictNormal_apply]
      exact hmemH n hn x)
  have hψ : ∀ (q : Gal(Ω/F) ⧸ N) (x : l), ((ψ q x : l) : κ') = ρ (Quotient.out q) x := by
    intro q x
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    change ((ρ (Quotient.out q)).restrictNormal l x : κ') = _
    rw [AlgEquiv.restrictNormal_apply]
  -- The kernel of `ψ` lies in the image of inertia.
  have hker : ψ.ker ≤ (separableInertia F).map (QuotientGroup.mk' N) := by
    intro q hq
    have hq' : ρ (Quotient.out q) ∈ l.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have h := congrArg (fun σ : l ≃ₐ[κ] l => ((σ ⟨x, hx⟩ : l) : κ')) (MonoidHom.mem_ker.mp hq)
      simp only [hψ] at h
      exact h
    rw [hfix] at hq'
    obtain ⟨n, hn, hρn⟩ := hq'
    refine ⟨Quotient.out q * n⁻¹, ?_, ?_⟩
    · have h : Quotient.out q * n⁻¹ ∈ separableInertia F := by
        rw [separableInertia_eq_ker, MonoidHom.mem_ker]
        change ρ (Quotient.out q * n⁻¹) = 1
        rw [map_mul, map_inv, hρn, mul_inv_cancel]
      exact h
    · rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        (QuotientGroup.eq_one_iff n).mpr hn, inv_one, mul_one, QuotientGroup.out_eq']
  have hcard : ¬ ringChar k ∣ Nat.card ψ.ker := fun h =>
    B.not_dvd_card_inertia_map N hN (h.trans (Subgroup.card_dvd_of_le hker))
  have hne : ((Nat.card ψ.ker : ℕ) : l) ≠ 0 := by
    intro h1
    apply hcard
    let φ : l →+* AlgebraicClosure k :=
      B.extensionIntegersResidue.toRingHom.comp (algebraMap l κ')
    have h2 := congrArg φ h1
    rw [map_natCast, map_zero] at h2
    rw [Algebra.ringChar_eq k (AlgebraicClosure k)]
    exact (ringChar.spec (AlgebraicClosure k) _).mp h2
  obtain ⟨c₁, hc₁⟩ := exists_sum_algEquiv_eq_one ψ hne
  refine ⟨B.extensionIntegersResidue (c₁ : κ'), fun n hn => ?_, ?_⟩
  · exact (B.residueAut_extensionIntegersResidue n _).trans (congrArg _ (hmemH n hn c₁))
  · have h : ∀ q : Gal(Ω/F) ⧸ N, B.residueAut (Quotient.out q) (B.extensionIntegersResidue c₁) =
        B.extensionIntegersResidue ((ψ q c₁ : l) : κ') := fun q =>
      (B.residueAut_extensionIntegersResidue _ _).trans (congrArg _ (hψ q c₁).symm)
    simp only [h]
    rw [← map_sum, ← IntermediateField.coe_sum, hc₁, IntermediateField.coe_one, map_one]

end Average

section Operators

variable {k : Type v} [Field k]

theorem TameOperator.onGrade_mul (τ : TameOperator k) (r : ℚ) (c y : AlgebraicClosure k) :
    τ.onGrade r (c * y) = τ.gamma c * τ.onGrade r y := by
  change τ.multiplier r * τ.gamma (c * y) = τ.gamma c * (τ.multiplier r * τ.gamma y)
  rw [map_mul]
  ring

theorem TameOperator.onGrade_zero (τ : TameOperator k) (y : AlgebraicClosure k) :
    τ.onGrade 0 y = τ.gamma y := by
  change τ.multiplier 0 * τ.gamma y = τ.gamma y
  unfold TameOperator.multiplier
  split
  · rw [Rat.num_zero, zpow_zero, one_mul]
  · rw [one_mul]

end Operators

namespace Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] rootsFinite

section Leads

/-- An element of the framed tame field lies in the filtration piece `r` and
has graded reduction `y` there. -/
def HasLead (P : TameGrading B) (r : ℚ) (x : B.tameField) (y : AlgebraicClosure k) : Prop :=
  ∃ h : x ∈ P.graded.piece r, P.graded.reduce r ⟨x, h⟩ = y

namespace HasLead

theorem reduce_eq {r : ℚ} {x : B.tameField} {y : AlgebraicClosure k} (h : HasLead P r x y)
    (hx : x ∈ P.graded.piece r) : P.graded.reduce r ⟨x, hx⟩ = y := by
  obtain ⟨_, e⟩ := h
  exact e

theorem zero (r : ℚ) : HasLead P r 0 0 := ⟨(P.graded.piece r).zero_mem, map_zero _⟩

theorem add {r : ℚ} {x x' : B.tameField} {y y' : AlgebraicClosure k} (h : HasLead P r x y)
    (h' : HasLead P r x' y') : HasLead P r (x + x') (y + y') := by
  obtain ⟨hx, e⟩ := h
  obtain ⟨hx', e'⟩ := h'
  exact ⟨(P.graded.piece r).add_mem hx hx', by rw [← e, ← e', ← map_add]; rfl⟩

theorem congr_depth {r r' : ℚ} (hr : r = r') {x : B.tameField} {y : AlgebraicClosure k}
    (h : HasLead P r x y) : HasLead P r' x y := hr ▸ h

theorem mul {r s : ℚ} {x x' : B.tameField} {y y' : AlgebraicClosure k} (h : HasLead P r x y)
    (h' : HasLead P s x' y') : HasLead P (r + s) (x * x') (y * y') := by
  obtain ⟨hx, e⟩ := h
  obtain ⟨hx', e'⟩ := h'
  exact ⟨P.mul_mem_piece hx hx', by rw [← e, ← e', ← P.reduce_mulPiece]; rfl⟩

theorem map {τ : TameOperator k} {σ : Gal(B.tameField/F)} (hσ : τ.Realizes B σ) {r : ℚ}
    {x : B.tameField} {y : AlgebraicClosure k} (h : HasLead P r x y) :
    HasLead P r (σ x) (τ.onGrade r y) := by
  obtain ⟨hx, e⟩ := h
  exact ⟨(P.onPiece σ r ⟨x, hx⟩).property,
    by rw [← e, ← P.reduce_onPiece tameEquivariance τ σ hσ r]; rfl⟩

theorem exists_lift (r : ℚ) (y : AlgebraicClosure k) (hy : ringChar k ∣ r.den → y = 0) :
    ∃ x, HasLead P r x y := by
  by_cases hr : ringChar k ∣ r.den
  · exact ⟨0, hy hr ▸ HasLead.zero r⟩
  · exact ⟨(P.sectionAt r hr y).val, (P.sectionAt r hr y).property, P.reduce_sectionAt r hr y⟩

end HasLead

/-- Additive lifts of a toral residue through the reduction of a piece. -/
theorem exists_toral_lift (d : ℚ) (z : ToralPoint D (AlgebraicClosure k))
    (hz : ringChar k ∣ d.den → z = 0) :
    ∃ w : ToralPoint D B.tameField, ∀ χ, HasLead P d (w χ) (z χ) := by
  by_cases hd : ringChar k ∣ d.den
  · refine ⟨0, fun χ => ?_⟩
    rw [hz hd, LinearMap.zero_apply, LinearMap.zero_apply]
    exact HasLead.zero d
  · obtain ⟨h, hh⟩ := Module.projective_lifting_property (P.graded.reduce d).toIntLinearMap z
      (P.reduce_surjective d hd)
    exact ⟨(P.graded.piece d).subtype.toIntLinearMap.comp h, fun χ =>
      ⟨(h χ).property, LinearMap.congr_fun hh χ⟩⟩

/-- Tame coordinates whose leading terms at depth `d` are `c` times `z`. -/
def Leads (P : TameGrading B) (v : ToralPoint D ℚ) (d : ℚ) (z : Residues R k)
    (c : AlgebraicClosure k) (w : ToralPoint D B.tameField × (R → B.tameField)) : Prop :=
  (∀ χ, HasLead P d (w.1 χ) (c * z.1 χ)) ∧ ∀ a, HasLead P (rootDepth v d a) (w.2 a) (c * z.2 a)

/-- Pairs of a scalar and tame coordinates leading with that scalar. -/
def leadSet (P : TameGrading B) (v : ToralPoint D ℚ) (d : ℚ) (z : Residues R k) :
    AddSubmonoid (AlgebraicClosure k × (ToralPoint D B.tameField × (R → B.tameField))) where
  carrier := {p | Leads P v d z p.1 p.2}
  zero_mem' := by
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · rw [Prod.fst_zero, zero_mul]
      exact HasLead.zero d
    · rw [Prod.fst_zero, zero_mul]
      exact HasLead.zero _
  add_mem' := by
    rintro ⟨c, w⟩ ⟨c', w'⟩ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · change HasLead P d (w.1 χ + w'.1 χ) ((c + c') * z.1 χ)
      rw [add_mul]
      exact (h₁ χ).add (h₁' χ)
    · change HasLead P _ (w.2 a + w'.2 a) ((c + c') * z.2 a)
      rw [add_mul]
      exact (h₂ a).add (h₂' a)

/-- Multiplication of all tame coordinates by one element. -/
def scale (l : B.tameField) (w : ToralPoint D B.tameField × (R → B.tameField)) :
    ToralPoint D B.tameField × (R → B.tameField) :=
  ((LinearMap.mulLeft ℤ l).comp w.1, fun a => l * w.2 a)

theorem Leads.scale {v : ToralPoint D ℚ} {d : ℚ} {z : Residues R k} {c : AlgebraicClosure k}
    {w : ToralPoint D B.tameField × (R → B.tameField)} (h : Leads P v d z c w) {l : B.tameField}
    {c' : AlgebraicClosure k} (hl : HasLead P 0 l c') :
    Leads P v d z (c' * c) (Facet.scale l w) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · have h' := (hl.mul (h.1 χ)).congr_depth (zero_add d)
    rw [← mul_assoc] at h'
    exact h'
  · have h' := (hl.mul (h.2 a)).congr_depth (zero_add _)
    rw [← mul_assoc] at h'
    exact h'

/-- Every element of the common grade has tame coordinates leading with it. -/
theorem exists_leads_one {t : Transport R k} {v : ToralPoint D ℚ} {d : ℚ} {z : Residues R k}
    (hz : z ∈ t.grade v d) : ∃ w, Leads P v d z 1 w := by
  obtain ⟨hz₁, hz₂, -, -⟩ := hz
  obtain ⟨w₁, hw₁⟩ := exists_toral_lift (P := P) d z.1 hz₁
  choose w₂ hw₂ using fun a : R => HasLead.exists_lift (P := P) (rootDepth v d a) (z.2 a) (hz₂ a)
  refine ⟨(w₁, w₂), fun χ => ?_, fun a => ?_⟩
  · rw [one_mul]
    exact hw₁ χ
  · rw [one_mul]
    exact hw₂ a

end Leads

section Vectors

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coefficient_smul_add (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    (g : Gal(K/F)) (p q : Additive (lieKernel M K)) : g • (p + q) = g • p + g • q :=
  map_add (lieKernelMapLinear M g.toAlgHom) p q

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coefficient_smul_sum (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    {J : Type*} (s : Finset J) (g : Gal(K/F)) (p : J → Additive (lieKernel M K)) :
    g • ∑ j ∈ s, p j = ∑ j ∈ s, g • p j :=
  map_sum (lieKernelMapLinear M g.toAlgHom) p s

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coefficient_smul_smul (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    (g : Gal(K/F)) (a : K) (p : Additive (lieKernel M K)) : g • (a • p) = g a • g • p :=
  (lieKernelMapLinear M g.toAlgHom).map_smulₛₗ a p

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Stabilizers of geometric Lie vectors are open in the Krull topology. -/
theorem isOpen_stabilizer (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (u : Additive (lieKernel M K)) :
    IsOpen (MulAction.stabilizer Gal(K/F) u : Set Gal(K/F)) := by
  let c := Lie.finiteCoordinates M
  let E := IntermediateField.adjoin F (Set.range (c.equiv (CommAlgCat.of F K) u))
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsSeparable.isSeparable F x).isIntegral)
  refine Subgroup.isOpen_mono (fun g hg => ?_) E.fixingSubgroup_isOpen
  rw [MulAction.mem_stabilizer_iff]
  apply (c.equiv (CommAlgCat.of F K)).injective
  have hn : c.equiv (CommAlgCat.of F K) (lieKernelMapLinear M g.toAlgHom u) =
      fun j => g (c.equiv (CommAlgCat.of F K) u j) :=
    c.naturality (CommAlgCat.ofHom g.toAlgHom) u
  refine hn.trans (funext fun j => ?_)
  exact (IntermediateField.mem_fixingSubgroup_iff E g).mp hg _
    (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)

@[simp] theorem geometricPoint_apply (X : ToralPoint D B.tameField) (χ : D.X) :
    B.geometricPoint X χ = (X χ : K) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem changePoint_apply (a : D.X ≃ₗ[ℤ] D.X) (s : K →ₗ[ℤ] K) (X : ToralPoint D K)
    (χ : D.X) : changePoint a s X χ = s (X (a.symm χ)) := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem galoisValues_apply (g : Gal(K/F)) (y : K) : galoisValues g y = g y := rfl

theorem Chart.expand_split (C : Chart R P) (X : ToralPoint D K) (x : R → K) :
    C.expand (X, x) = C.expand (X, 0) + C.expand (0, x) := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem Chart.expand_zero_left (C : Chart R P) (x : R → K) :
    C.expand (0, x) = ∑ a, x a • C.root a := C.roots x

/-- The geometric Lie vector with the given tame coordinates. -/
def Chart.tameVector (C : Chart R P) :
    (ToralPoint D B.tameField × (R → B.tameField)) →+ Additive (lieKernel C.G K) where
  toFun w := C.expand (B.geometricPoint w.1, fun a => (w.2 a).val)
  map_zero' := by
    rw [← map_zero C.expand]
    congr 1
  map_add' w w' := by
    rw [← map_add]
    congr 1

theorem Chart.tameVector_apply (C : Chart R P) (w : ToralPoint D B.tameField × (R → B.tameField)) :
    C.tameVector w = C.expand (B.geometricPoint w.1, fun a => (w.2 a).val) := rfl

theorem Chart.tameVector_scale (C : Chart R P) (l : B.tameField)
    (w : ToralPoint D B.tameField × (R → B.tameField)) :
    C.tameVector (Facet.scale l w) = (l : K) • C.tameVector w := by
  rw [tameVector_apply, tameVector_apply, ← map_smul]
  congr 1

end Vectors

section Transport

/-- Every absolute Galois element restricts to the framed tame field and
induces the residue action of the tame operator realized by the restriction. -/
theorem exists_operator (B : TameFrame A) (g : Gal(K/F)) :
    ∃ (σ : Gal(B.tameField/F)) (τ : TameOperator k), τ.Realizes B σ ∧
      (∀ x : B.tameField, g x.val = (σ x).val) ∧ τ.gamma = B.residueAut g := by
  have := B.normal_tameField
  let σ : Gal(B.tameField/F) := g.restrictNormal B.tameField
  have hσ : ∀ x : B.tameField, g x.val = (σ x).val := fun x =>
    (AlgEquiv.restrictNormal_commutes g B.tameField x).symm
  obtain ⟨τ, hτ, -⟩ := B.existsUnique_operator σ
  exact ⟨σ, τ, hτ, hσ, ((B.realizes_iff τ σ g (fun x => (hσ x).symm)).mp hτ).1.symm⟩

/-- Galois elements fixing the framed tame field fix every geometric Lie
vector with tame coordinates. -/
theorem Chart.Realizes.smul_tameVector_of_fixing {C : Chart R P} {t : Transport R k}
    (hC : C.Realizes t) (g : Gal(K/F)) (hg : ∀ x : B.tameField, g x.val = x.val)
    (w : ToralPoint D B.tameField × (R → B.tameField)) :
    g • C.tameVector w = C.tameVector w := by
  obtain ⟨τ, hτ, -⟩ := B.existsUnique_operator 1
  have hR : τ.RealizedBy B g := ⟨1, hτ, fun x => (hg x).trans rfl⟩
  have hR₁ : τ.RealizedBy B 1 := ⟨1, hτ, fun x => rfl⟩
  have hX : changePoint (t.weight τ) (galoisValues g) (B.geometricPoint w.1) =
      changePoint (t.weight τ) (galoisValues 1) (B.geometricPoint w.1) := by
    ext χ
    simp only [changePoint_apply, galoisValues_apply, geometricPoint_apply, hg, AlgEquiv.one_apply]
  have hroot : g • C.expand (0, fun a => (w.2 a).val) = C.expand (0, fun a => (w.2 a).val) := by
    rw [C.expand_zero_left, coefficient_smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [coefficient_smul_smul, hC.tame g hg a, hg]
  rw [tameVector_apply, C.expand_split, coefficient_smul_add, hroot, hC.tangent τ g hR, hX,
    ← hC.tangent τ 1 hR₁, one_smul]

/-- The action of a Galois element on a geometric Lie vector with tame
coordinates, and its effect on the leading terms. -/
theorem Chart.Realizes.transport {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} {d : ℚ} (hv : t.Position v) {z : Residues R k} (hz : z ∈ t.grade v d)
    (g : Gal(K/F)) {c : AlgebraicClosure k} {w : ToralPoint D B.tameField × (R → B.tameField)}
    (hw : Leads P v d z c w) :
    ∃ w', g • C.tameVector w = C.tameVector w' ∧ Leads P v d z (B.residueAut g c) w' := by
  obtain ⟨σ, τ, hτ, hσ, hγ⟩ := exists_operator B g
  have hR : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
  choose m hm₁ hm₂ using hC.multiplier τ g hR
  obtain ⟨-, -, hz₃, hz₄⟩ := hz
  let e := t.index τ
  let w' : ToralPoint D B.tameField × (R → B.tameField) :=
    ((σ.toAlgHom.toLinearMap.restrictScalars ℤ).comp (w.1.comp (t.weight τ).symm.toLinearMap),
      fun b => σ (w.2 (e.symm b)) * (m (e.symm b)).val)
  have h₁ : g • C.expand (B.geometricPoint w.1, 0) = C.expand (B.geometricPoint w'.1, 0) := by
    rw [hC.tangent τ g hR]
    congr 2
    ext χ
    simp only [changePoint_apply, galoisValues_apply, geometricPoint_apply, hσ]
    rfl
  have h₂ : g • C.expand (0, fun a => (w.2 a).val) = C.expand (0, fun b => (w'.2 b).val) := by
    rw [C.expand_zero_left, C.expand_zero_left, coefficient_smul_sum]
    conv_rhs => rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [w', e]
    rw [Equiv.symm_apply_apply, coefficient_smul_smul, hm₂ a, smul_smul, MulMemClass.coe_mul, ← hσ]
  refine ⟨w', ?_, fun χ => ?_, fun b => ?_⟩
  · rw [tameVector_apply, tameVector_apply, C.expand_split, coefficient_smul_add, h₁, h₂,
      ← C.expand_split]
  · have h := (hw.1 ((t.weight τ).symm χ)).map hτ
    rw [TameOperator.onGrade_mul, ← hz₃ τ, LinearEquiv.apply_symm_apply, hγ] at h
    exact h
  · obtain ⟨a, rfl⟩ := e.surjective b
    have hm : HasLead P (t.shift τ a) (m a).val (t.residue τ a) := ⟨(m a).property, hm₁ a⟩
    have hd : rootDepth v d a + t.shift τ a = rootDepth v d (e a) := by
      unfold rootDepth
      have := hv τ a
      linarith
    have h := (((hw.2 a).map hτ).mul hm).congr_depth hd
    simp only [w', e]
    rw [Equiv.symm_apply_apply, hz₄ τ a]
    convert h using 1
    rw [TameOperator.onGrade_mul, hγ]
    ring

end Transport

section Average

/-- The fixing group of the framed tame field is normal. -/
theorem fixingSubgroup_tameField_normal (B : TameFrame A) :
    (B.tameField.fixingSubgroup : Subgroup Gal(K/F)).Normal := by
  have := B.normal_tameField
  refine ⟨fun n hn b => ?_⟩
  rw [IntermediateField.mem_fixingSubgroup_iff] at hn ⊢
  intro x hx
  have hx' : b⁻¹ x ∈ B.tameField := by
    have h := AlgEquiv.restrictNormal_commutes b⁻¹ B.tameField ⟨x, hx⟩
    change b⁻¹ (algebraMap B.tameField K ⟨x, hx⟩) ∈ B.tameField
    rw [← h]
    exact SetLike.coe_mem _
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hn _ hx', ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The normal core of an open subgroup of a compact group is open. -/
theorem isOpen_normalCore {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (S : Subgroup G) (hS : IsOpen (S : Set G)) :
    IsOpen (S.normalCore : Set G) := by
  have : Finite (G ⧸ S) := Subgroup.quotient_finite_of_isOpen S hS
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ (S.normalCore_isClosed (S.isClosed_of_isOpen hS))

/-- A Galois element whose residue action fixes `c` fixes the chosen degree
zero lift of `c`. -/
theorem sectionAt_zero_fixed (g : Gal(K/F)) {c : AlgebraicClosure k} (hc : B.residueAut g c = c)
    (h0 : ¬ ringChar k ∣ (0 : ℚ).den) :
    g ((P.sectionAt 0 h0 c).val : K) = ((P.sectionAt 0 h0 c).val : K) := by
  obtain ⟨σ, τ, hτ, hσ, hγ⟩ := exists_operator B g
  rw [hσ, tameEquivariance P τ σ hτ 0 h0 c, TameOperator.onGrade_zero, hγ, hc]

end Average

/-- Every simultaneous fixed residue has a rational lift. -/
theorem liftGradeStatement : LiftGradeStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t hC f v d hv z hz
  obtain ⟨w, hw⟩ := exists_leads_one (P := P) hz
  let S := MulAction.stabilizer Gal(SeparableClosure F/F) (C.tameVector w)
  have hSo : IsOpen (S : Set Gal(SeparableClosure F/F)) := isOpen_stabilizer C.G _
  have hTS : B.tameField.fixingSubgroup ≤ S := fun g hg =>
    hC.smul_tameVector_of_fixing g
      (fun x => (IntermediateField.mem_fixingSubgroup_iff _ g).mp hg _ x.property) w
  let N := S.normalCore
  have hNo : IsOpen (N : Set Gal(SeparableClosure F/F)) := isOpen_normalCore S hSo
  have : Finite (Gal(SeparableClosure F/F) ⧸ N) := Subgroup.quotient_finite_of_isOpen N hNo
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : Fintype (Gal(SeparableClosure F/F) ⧸ N) := Fintype.ofFinite _
  have := fixingSubgroup_tameField_normal B
  have hTN : B.tameField.fixingSubgroup ≤ N := Subgroup.normal_le_normalCore.mpr hTS
  obtain ⟨c, hcN, hcsum⟩ := B.exists_residueAut_average N hNo hTN
  have h0 : ¬ ringChar k ∣ (0 : ℚ).den := by
    simpa using (CharP.ringChar_ne_one : ringChar k ≠ 1)
  let l := P.sectionAt 0 h0 c
  have hl : HasLead P 0 l.val c := ⟨l.property, P.reduce_sectionAt 0 h0 c⟩
  have hw₀ : Leads P v d z c (scale l.val w) := by
    have h := hw.scale hl
    rwa [mul_one] at h
  set y := C.tameVector (scale l.val w) with hy
  have hfixN : ∀ n ∈ N, n • y = y := by
    intro n hn
    rw [hy, C.tameVector_scale, coefficient_smul_smul, sectionAt_zero_fixed n (hcN n hn) h0]
    congr 1
    exact Subgroup.normalCore_le S hn
  choose W hW hWl using fun q : Gal(SeparableClosure F/F) ⧸ N => hC.transport hv hz (Quotient.out q) hw₀
  let Wt := ∑ q, W q
  have hlead : Leads P v d z 1 Wt := by
    have h := AddSubmonoid.sum_mem (leadSet P v d z) (t := Finset.univ)
      (f := fun q => (B.residueAut (Quotient.out q) c, W q)) (fun q _ => hWl q)
    change Leads P v d z (∑ q, (B.residueAut (Quotient.out q) c, W q)).1
      (∑ q, (B.residueAut (Quotient.out q) c, W q)).2 at h
    simp only [Prod.fst_sum, Prod.snd_sum] at h
    convert h using 1
    exact hcsum.symm
  have hY : C.tameVector Wt = ∑ q : Gal(SeparableClosure F/F) ⧸ N, Quotient.out q • y := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => (hW q).symm
  have hfix : ∀ g : Gal(SeparableClosure F/F), g • C.tameVector Wt = C.tameVector Wt := by
    intro g
    rw [hY, coefficient_smul_sum]
    simp only [smul_smul]
    rw [← Equiv.sum_comp (Equiv.mulLeft (g : Gal(SeparableClosure F/F) ⧸ N)) (fun q => Quotient.out q • y)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Equiv.coe_mulLeft]
    have hn : (Quotient.out ((g : Gal(SeparableClosure F/F) ⧸ N) * q))⁻¹ * (g * Quotient.out q) ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    rw [← mul_inv_cancel_left (Quotient.out ((g : Gal(SeparableClosure F/F) ⧸ N) * q)) (g * Quotient.out q),
      mul_smul, hfixN _ hn]
  obtain ⟨X, hX⟩ := Lie.exists_lieKernelMapLinear_eq_of_fixed F (SeparableClosure F) C.G
    ⟨C.tameVector Wt, fun g => hfix g⟩
  have hcoords : f.coords X = Wt := by
    have h := C.expand.injective ((f.spec X).trans hX)
    rw [Prod.mk.injEq] at h
    refine Prod.ext (LinearMap.ext fun χ => Subtype.val_injective ?_)
      (funext fun a => Subtype.val_injective ?_)
    · exact LinearMap.congr_fun h.1 χ
    · exact congrFun h.2 a
  have hlead' : Leads P v d z 1 (f.coords X) := hcoords ▸ hlead
  have hXl : X ∈ f.lattice v d := ⟨fun χ => (hlead'.1 χ).1, fun a => (hlead'.2 a).1⟩
  refine ⟨⟨X, hXl⟩, Prod.ext (LinearMap.ext fun χ => ?_) (funext fun a => ?_)⟩
  · have h := (hlead'.1 χ).reduce_eq (hXl.1 χ)
    rw [one_mul] at h
    exact h
  · have h := (hlead'.2 a).reduce_eq (hXl.2 a)
    rw [one_mul] at h
    exact h

end Facet

end Langlands.Endoscopy.Weighted
