import Langlands.Endoscopy.Weighted.TameFrobeniusExponent
import Langlands.Endoscopy.Weighted.TameSplitting
import Langlands.Endoscopy.Weighted.TameKummerNorm
import Langlands.Endoscopy.Weighted.TameGrading

/-! # Tame coordinates of automorphisms, lattice actions and monomial values -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalGalois LocalGalois.Separable Henniart.Laumon IsLocalRing ValuativeRel
open LocalDuality Representation

set_option backward.isDefEq.respectTransparency false

universe u

/-- The denominator of `S / n` divides `n`, so it is prime to the residue characteristic when
`n` is. -/
theorem TameIndex.not_dvd_den_div {p : ℕ} (n : TameIndex p) (S : ℤ) :
    ¬ p ∣ ((S : ℚ) / (n.val : ℚ)).den := by
  intro h
  apply n.prop.2
  have h1 := Rat.den_dvd S (n.val : ℤ)
  rw [Rat.divInt_eq_div, Int.cast_natCast] at h1
  exact h.trans (Int.natCast_dvd_natCast.mp h1)

/-- If `S / n = a / d` in lowest terms, then `S = a · (n / d)`. -/
theorem TameIndex.eq_num_mul {p : ℕ} (n : TameIndex p) (S : ℤ) :
    S = ((S : ℚ) / (n.val : ℚ)).num *
      ((n.val / ((S : ℚ) / (n.val : ℚ)).den : ℕ) : ℤ) := by
  set r : ℚ := (S : ℚ) / (n.val : ℚ) with hr
  have hn : (n.val : ℚ) ≠ 0 := by exact_mod_cast n.prop.1.ne'
  have hd : r.den ∣ n.val := by
    have h1 := Rat.den_dvd S (n.val : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast] at h1
    exact Int.natCast_dvd_natCast.mp h1
  obtain ⟨t, ht⟩ := hd
  have hden : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  have h2 : (S : ℚ) * r.den = r.num * n.val := by
    rw [← Rat.mul_den_eq_num r, hr]
    field_simp
  rw [ht, Nat.mul_div_cancel_left _ r.den_pos]
  have h3 : (S : ℚ) = r.num * t := by
    rw [ht, Nat.cast_mul] at h2
    have : (S : ℚ) * r.den = (r.num * t) * r.den := by rw [h2]; ring
    exact mul_right_cancel₀ hden this
  exact_mod_cast h3

section Field

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "U" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F

/-- Automorphisms with the same residue action on the `N`-th roots of unity of `k̄` agree on
the `N`-th roots of unity of `Ω`. -/
theorem TameFrame.apply_eq_of_residueAut (B : TameFrame A) {g h : Gal(Ω/F)}
    {N : TameIndex (ringChar k)}
    (hgh : ∀ x : AlgebraicClosure k, x ^ N.val = 1 → B.residueAut g x = B.residueAut h x)
    {ζ : Ω} (hζ : ζ ^ N.val = 1) : g ζ = h ζ := by
  have hU : ζ ∈ U := A.mem_inertiaFixedField_of_pow_eq_one N hζ
  have hO : (⟨ζ, hU⟩ : U) ∈ O :=
    mem_fixedFieldIntegers_of_pow_eq_one N.prop.1.ne' (Subtype.ext (by simpa using hζ))
  set v : O := ⟨⟨ζ, hU⟩, hO⟩ with hv
  have hvζ : ((v : U) : Ω) = ζ := rfl
  have hpow : ∀ w : Gal(Ω/F), unramifiedIntegerMap w v ^ N.val = 1 := fun w =>
    fixedFieldIntegers_ext (by
      rw [SubmonoidClass.coe_pow, IntermediateField.coe_pow, coe_unramifiedIntegerMap, hvζ,
        ← map_pow, hζ, map_one]
      rfl)
  have hv1 : v ^ N.val = 1 := fixedFieldIntegers_ext (by
    rw [SubmonoidClass.coe_pow, IntermediateField.coe_pow, hvζ, hζ]
    rfl)
  have hres := hgh (B.residue (IsLocalRing.residue O v)) (by rw [← map_pow, ← map_pow, hv1, map_one, map_one])
  rw [B.residueAut_apply g (coe_unramifiedIntegerMap g v),
    B.residueAut_apply h (coe_unramifiedIntegerMap h v)] at hres
  have heq := fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq (A.isUnit_natCast N.prop.2)
    (hpow g) (hpow h) (B.residue.injective hres)
  rw [← hvζ, ← coe_unramifiedIntegerMap, ← coe_unramifiedIntegerMap, heq]

/-- Powers of an automorphism fixing all chosen roots fix them. -/
theorem TameFrame.pow_apply_root (B : TameFrame A) {f : Gal(Ω/F)}
    (hf : ∀ e, f (B.root e) = B.root e) (j : ℕ) (e : TameIndex (ringChar k)) :
    (f ^ j) (B.root e) = B.root e := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, AlgEquiv.mul_apply, hf e, ih]

/-- Composing with an automorphism fixing the chosen roots transports the root ratios. -/
theorem TameFrame.galRootRatio_mul_of_fixes (B : TameFrame A) {f : Gal(Ω/F)}
    (hf : ∀ e, f (B.root e) = B.root e) (h : Gal(Ω/F)) (e : TameIndex (ringChar k)) :
    B.galRootRatio (f * h) e = unramifiedIntegerMap f (B.galRootRatio h e) := by
  apply B.galRootRatio_eq_of_apply_root
  rw [AlgEquiv.mul_apply, B.apply_root_eq_mul h e, map_mul, hf e, coe_unramifiedIntegerMap]

/-- The residue of the root ratio of `f h`, for `f` fixing the chosen roots. -/
theorem TameFrame.residue_galRootRatio_mul_of_fixes (B : TameFrame A) {f : Gal(Ω/F)}
    (hf : ∀ e, f (B.root e) = B.root e) (h : Gal(Ω/F)) (e : TameIndex (ringChar k)) :
    B.residue (IsLocalRing.residue O (B.galRootRatio (f * h) e)) =
      B.residueAut f (B.residue (IsLocalRing.residue O (B.galRootRatio h e))) := by
  rw [B.galRootRatio_mul_of_fixes hf, B.residueAut_apply f (coe_unramifiedIntegerMap f _)]

/-- The Kummer factor of a restriction: `φ_χ(σ|_{E_n}) = σ(ϖ_n) ^ ⟨σ⁻¹ χ, x⟩`. -/
theorem TameFrame.kummerFactor_restrictNormal (B : TameFrame A) (n : TameIndex (ringChar k))
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T)) (σ : Gal(Ω/F))
    (χ : geometricCharacters T) :
    B.kummerFactor n T x χ (σ.restrictNormal (B.kummerField n)) =
      σ (B.root n) ^ latticePairing _ (characterLattice.galoisRepresentation F Ω T σ⁻¹ χ)
        (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x) := by
  have h := B.kummerFactor_galois n T hE x σ χ 1
  rw [mul_one] at h
  rw [← h, TameFrame.kummerFactor, map_zpow₀, map_one, Module.End.one_apply]
  rfl

/-- A product of monomials `(u_i ϖ_n) ^ {E_i}` with `n`-th roots of unity `u_i` of the
maximal unramified extension equals `ϖ^{S/n} · teich(W)`, where `S = Σ E_i` and
`W = ∏ ū_i ^ {E_i}`. -/
theorem TameFrame.prod_mul_root_zpow (B : TameFrame A) (G : TameGrading B)
    (n : TameIndex (ringChar k)) {ι : Type*} (s : Finset ι) (u : ι → O)
    (hu : ∀ i, u i ^ n.val = 1) (E : ι → ℤ) :
    ∏ i ∈ s, (((u i : U) : Ω) * B.root n) ^ E i =
      B.power (((∑ i ∈ s, E i : ℤ) : ℚ) / (n.val : ℚ)) (TameIndex.not_dvd_den_div n _) *
        ((G.teich (∏ i ∈ s, B.residue (IsLocalRing.residue O (u i)) ^ E i) : U) : Ω) := by
  have hn0 : n.val ≠ 0 := n.prop.1.ne'
  -- the uniformizer part
  have hroot : ∏ i ∈ s, B.root n ^ E i = B.power (((∑ i ∈ s, E i : ℤ) : ℚ) / (n.val : ℚ))
      (TameIndex.not_dvd_den_div n _) := by
    have hsum : ∀ t : Finset ι, ∏ i ∈ t, B.root n ^ E i = B.root n ^ (∑ i ∈ t, E i) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simp
      | cons i t hi ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ (B.tameRoot_ne_zero n)]
    rw [hsum, TameFrame.power]
    set S : ℤ := ∑ i ∈ s, E i
    set r : ℚ := (S : ℚ) / (n.val : ℚ)
    have hd : r.den ∣ n.val := by
      have h1 := Rat.den_dvd S (n.val : ℤ)
      rw [Rat.divInt_eq_div, Int.cast_natCast] at h1
      exact Int.natCast_dvd_natCast.mp h1
    have hc := B.compatible (tameDen r (TameIndex.not_dvd_den_div n S)) n hd
    rw [← hc, ← zpow_natCast, ← zpow_mul, mul_comm]
    congr 1
    exact TameIndex.eq_num_mul n S
  -- the unit part
  let w : ι → Oˣ := fun i => Units.ofPowEqOne (u i) n.val (hu i) hn0
  have hw : ∀ i, ((w i : O)) = u i := fun i => rfl
  set W : AlgebraicClosure k := ∏ i ∈ s, B.residue (IsLocalRing.residue O (u i)) ^ E i with hW
  let φ : O →+* Ω := (algebraMap U Ω).comp (algebraMap O U)
  let ψ : O →+* AlgebraicClosure k := B.residue.toRingHom.comp (IsLocalRing.residue O)
  have hφ : ∀ t : Finset ι, ((Units.map (φ : O →* Ω) (∏ i ∈ t, w i ^ E i) : Ωˣ) : Ω) =
      ∏ i ∈ t, ((u i : U) : Ω) ^ E i := by
    intro t
    rw [map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hψ : ((Units.map (ψ : O →* AlgebraicClosure k) (∏ i ∈ s, w i ^ E i) :
      (AlgebraicClosure k)ˣ) : AlgebraicClosure k) = W := by
    rw [map_prod, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
    rfl
  have hW0 : W ≠ 0 := by
    rw [← hψ]
    exact Units.ne_zero _
  obtain ⟨m, hm, hteich⟩ := G.teich_order W hW0
  have hN : ¬ ringChar k ∣ n.val * (Nat.card k ^ m - 1) := by
    have hp := CharP.char_is_prime k (ringChar k)
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact n.prop.2 h
    · exact (frobeniusIndex k m hm).prop.2 h
  have hpow1 : ((∏ i ∈ s, w i ^ E i : Oˣ) : O) ^ (n.val * (Nat.card k ^ m - 1)) = 1 := by
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
    have : ∀ i ∈ s, (w i ^ E i) ^ n.val = 1 := fun i _ => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have : w i ^ n.val = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hw, hu i]; rfl)
      rw [this, one_zpow]
    rw [Finset.prod_eq_one this, Units.val_one, one_pow]
  have hpow2 : G.teich W ^ (n.val * (Nat.card k ^ m - 1)) = 1 := by
    rw [mul_comm, pow_mul, hteich, one_pow]
  have heq : ((∏ i ∈ s, w i ^ E i : Oˣ) : O) = G.teich W := by
    refine fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq (A.isUnit_natCast hN) hpow1 hpow2 ?_
    apply B.residue.injective
    rw [G.residue_teich]
    exact hψ
  have hunit : ∏ i ∈ s, ((u i : U) : Ω) ^ E i = ((G.teich W : U) : Ω) := by
    rw [← hφ s, ← heq]
    rfl
  rw [← hroot, ← hunit, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [mul_zpow, mul_comm]

end Field

section Lattice

variable {F : Type*} [Field F] {L : Type*} [Field L]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

theorem latticeAction_mul {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (g h : Gal(SeparableClosure F/F)) :
    latticeAction e (g * h) = latticeAction e g ∘ₗ latticeAction e h := by
  refine LinearMap.ext fun χ => ?_
  simp [latticeAction, map_mul, Module.End.mul_apply]

theorem latticeAction_one {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T) :
    latticeAction e 1 = LinearMap.id := by
  refine LinearMap.ext fun χ => ?_
  simp [latticeAction]

/-- Equal lattice actions have equal inverses. -/
theorem latticeAction_inv_eq {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (e' : X ≃ₗ[ℤ] geometricCharacters U) {g : Gal(SeparableClosure F/F)}
    {g' : Gal(SeparableClosure L/L)} (h : latticeAction e g = latticeAction e' g') :
    latticeAction e g⁻¹ = latticeAction e' g'⁻¹ := by
  calc latticeAction e g⁻¹
      = latticeAction e g⁻¹ ∘ₗ (latticeAction e' g' ∘ₗ latticeAction e' g'⁻¹) := by
        rw [← latticeAction_mul, mul_inv_cancel, latticeAction_one, LinearMap.comp_id]
    _ = (latticeAction e g⁻¹ ∘ₗ latticeAction e g) ∘ₗ latticeAction e' g'⁻¹ := by
        rw [h, LinearMap.comp_assoc]
    _ = latticeAction e' g'⁻¹ := by
        rw [← latticeAction_mul, inv_mul_cancel, latticeAction_one, LinearMap.id_comp]

/-- Equal lattice actions are preserved by multiplication. -/
theorem latticeAction_mul_eq {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (e' : X ≃ₗ[ℤ] geometricCharacters U) {g h : Gal(SeparableClosure F/F)}
    {g' h' : Gal(SeparableClosure L/L)} (hg : latticeAction e g = latticeAction e' g')
    (hh : latticeAction e h = latticeAction e' h') :
    latticeAction e (g * h) = latticeAction e' (g' * h') := by
  rw [latticeAction_mul, latticeAction_mul, hg, hh]

/-- Equal lattice actions are preserved by powers. -/
theorem latticeAction_pow_eq {X : Type*} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (e' : X ≃ₗ[ℤ] geometricCharacters U) {g : Gal(SeparableClosure F/F)}
    {g' : Gal(SeparableClosure L/L)} (hg : latticeAction e g = latticeAction e' g') (j : ℕ) :
    latticeAction e (g ^ j) = latticeAction e' (g' ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, latticeAction_one, latticeAction_one]
  | succ j ih => rw [pow_succ, pow_succ, latticeAction_mul_eq e e' ih hg]

end Lattice

section Chart

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {U : CommGroupScheme (Spec (CommRingCat.of L))}

namespace LabelledChart

/-- Automorphisms of the two separable closures with the same tame coordinates (residue
action and residues of the root ratios) act in the same way on the characters. -/
theorem latticeAction_eq_of_residue (A : LabelledChart P ρ S l T)
    (B : LabelledChart Q ρ S l U)
    (hp : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure k))
    {g : Gal(SeparableClosure F/F)} {g' : Gal(SeparableClosure L/L)}
    (hres : P.tame.residueAut g = Q.tame.residueAut g')
    (hroot : ∀ e, P.tame.residue (residue _ (P.tame.galRootRatio g e)) =
      Q.tame.residue (residue _ (Q.tame.galRootRatio g' e))) :
    latticeAction A.characters g = latticeAction B.characters g' := by
  have := P.tame.normal_tameField
  have := Q.tame.normal_tameField
  have hσ : ∀ a : P.tame.tameField,
      ((g.restrictNormal P.tame.tameField a : P.tame.tameField) : SeparableClosure F) = g a :=
    fun a => AlgEquiv.restrictNormal_apply P.tame.tameField g a
  have hσ' : ∀ b : Q.tame.tameField,
      ((g'.restrictNormal Q.tame.tameField b : Q.tame.tameField) : SeparableClosure L) =
        g' b :=
    fun b => AlgEquiv.restrictNormal_apply Q.tame.tameField g' b
  obtain ⟨τ, hτ, -⟩ := P.tame.existsUnique_operator (g.restrictNormal P.tame.tameField)
  obtain ⟨h1, h2⟩ := (P.tame.realizes_iff τ _ g hσ).mp hτ
  have hτ' : τ.Realizes Q.tame (g'.restrictNormal Q.tame.tameField) :=
    (Q.tame.realizes_iff τ _ g' hσ').mpr ⟨hres.symm.trans h1, fun e => (hroot e).symm.trans (h2 e)⟩
  exact A.latticeAction_eq_of_realizes B hp hτ (fun a => (hσ a).symm) hτ' (fun b => (hσ' b).symm)

/-- The pairing of a transported character with the chart cocharacter of `y`. -/
theorem pairing_galoisRepresentation (A : LabelledChart P ρ S l T) (σ : Gal(SeparableClosure F/F))
    (χ : D.X) (y : D.Y) :
    latticePairing _ (characterLattice.galoisRepresentation F (SeparableClosure F) T σ
      (A.characters χ)) (A.cocharacters y) =
      D.datum.toLinearMap (latticeAction A.characters σ χ) y := by
  rw [← A.pairing]
  congr 1
  simp [latticeAction]

end LabelledChart

end Chart

end Langlands.Endoscopy.Weighted
