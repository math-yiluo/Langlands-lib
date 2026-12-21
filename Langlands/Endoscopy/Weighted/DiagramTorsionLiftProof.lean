import Langlands.Endoscopy.Weighted.DiagramTorsionLift
import Langlands.Endoscopy.Weighted.IntegralGalois
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsionProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.GroupScheme.Torus.CocharacterSplitting
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof

/-! # Prime-to-residue-characteristic lifts in an unramified diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable CharZeroLocalField UnramifiedUnitLangProof

universe u

namespace DiagramTorsionLift

section Groups

variable {A B Γ : Type*} [CommGroup A] [Group B] [Group Γ]
  [MulDistribMulAction Γ A] [MulDistribMulAction Γ B] {p : ℕ}

private theorem torsion_mul {x y : A} (hx : DiagramTorsion p x) (hy : DiagramTorsion p y) :
    DiagramTorsion p (x * y) := by
  obtain ⟨m, hm, hpm, hxm⟩ := hx
  obtain ⟨n, hn, hpn, hyn⟩ := hy
  refine ⟨m * n, Nat.mul_pos hm hn, hpm.mul_right hpn, ?_⟩
  rw [mul_pow, pow_mul, hxm, one_pow, one_mul, Nat.mul_comm, pow_mul, hyn, one_pow]

/-- The image of `1 - τ` inherits divisibility from the source. -/
private theorem kernel_root (f : A →* B) (τ : A →* A)
    (hker : ∀ x, f x = 1 ↔ ∃ t, x = t * (τ t)⁻¹)
    (hdiv : ∀ (n : ℕ), 0 < n → ∀ x : A, ∃ y, y ^ n = x)
    {c : A} (hc : f c = 1) {n : ℕ} (hn : 0 < n) :
    ∃ y, f y = 1 ∧ y ^ n = c := by
  obtain ⟨t, rfl⟩ := (hker c).mp hc
  obtain ⟨x, rfl⟩ := hdiv n hn t
  refine ⟨x * (τ x)⁻¹, (hker _).mpr ⟨x, rfl⟩, ?_⟩
  rw [mul_pow, inv_pow, map_pow]

/-- A root of the defect gives a solution by taking its twisted product. -/
private theorem correct (f : A →* B) (σ : Γ) (hf : ∀ x, f (σ • x) = σ • f x)
    (hroot : ∀ c, f c = 1 → ∀ n : ℕ, 0 < n → ∃ y, f y = 1 ∧ y ^ n = c)
    {d m : ℕ} (hm : 0 < m) (hpm : p.Coprime m)
    (hact : ∀ x : A, DiagramTorsion p x → σ ^ d • x = x ^ (m + 1))
    {c : A} (hc : f c = 1) (ht : DiagramTorsion p c) :
    ∃ v, f v = 1 ∧ DiagramTorsion p v ∧ σ • v = c * v := by
  obtain ⟨r, hr, hpr, hcr⟩ := ht
  obtain ⟨y, hy, hym⟩ := hroot c hc m hm
  have hyr : y ^ (m * r) = 1 := by rw [pow_mul, hym, hcr]
  have hty : DiagramTorsion p y := ⟨_, Nat.mul_pos hm hr, hpm.mul_right hpr, hyr⟩
  let v := twistedProduct σ y d
  refine ⟨v, ?_, ⟨m * r, Nat.mul_pos hm hr, hpm.mul_right hpr, ?_⟩, ?_⟩
  · exact twistedProduct_mem f.ker (fun x hx => show f (σ • x) = 1 by
      rw [hf, show f x = 1 from hx, smul_one]) hy d
  · unfold v
    clear v hact
    induction d with
    | zero => rw [twistedProduct_zero, one_pow]
    | succ k ih =>
      rw [twistedProduct_succ, mul_pow, ← smul_pow', ih, smul_one, hyr, one_mul]
  · apply mul_right_cancel (b := y)
    calc
      σ • v * y = twistedProduct σ y (d + 1) := (twistedProduct_succ σ y d).symm
      _ = (σ ^ d • y) * v := by rw [twistedProduct_add, twistedProduct_one]
      _ = c * v * y := by rw [hact y hty, pow_succ, hym, mul_right_comm]

/-- First lift with a prescribed annihilator, then correct the Frobenius equation. -/
private theorem lift (f : A →* B) (τ : A →* A) (σ : Γ) (hf : ∀ x, f (σ • x) = σ • f x)
    (hsurj : Function.Surjective f) (hker : ∀ x, f x = 1 ↔ ∃ t, x = t * (τ t)⁻¹)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ x : A, ∃ y, y ^ n = x)
    {d m : ℕ} (hm : 0 < m) (hpm : p.Coprime m)
    (hact : ∀ x : A, DiagramTorsion p x → σ ^ d • x = x ^ (m + 1))
    {z : A} (hz : DiagramTorsion p z) {b : B} (hb : DiagramTorsion p b)
    (he : σ • b = f z * b) :
    ∃ ρ, DiagramTorsion p ρ ∧ f ρ = b ∧ σ • ρ = z * ρ := by
  have hroot (c : A) (hc : f c = 1) (n : ℕ) (hn : 0 < n) := kernel_root f τ hker hdiv hc hn
  obtain ⟨r, hr, hpr, hbr⟩ := hb
  obtain ⟨x, hx⟩ := hsurj b
  obtain ⟨t, ht, htr⟩ := hroot (x ^ r) (by rw [map_pow, hx, hbr]) r hr
  let a := x * t⁻¹
  have ha : f a = b := by
    unfold a
    rw [map_mul, map_inv, ht, inv_one, mul_one, hx]
  have har : a ^ r = 1 := by
    unfold a
    rw [mul_pow, inv_pow, htr, mul_inv_cancel]
  have hta : DiagramTorsion p a := ⟨r, hr, hpr, har⟩
  let c := z * a * (σ • a)⁻¹
  have hc : f c = 1 := by
    unfold c
    rw [map_mul, map_mul, map_inv, hf, ha, he, mul_inv_cancel]
  have htc : DiagramTorsion p c := torsion_mul (torsion_mul hz hta)
    ⟨r, hr, hpr, by rw [inv_pow, ← smul_pow', har, smul_one, inv_one]⟩
  obtain ⟨v, hv, htv, hσv⟩ := correct f σ hf hroot hm hpm hact hc htc
  refine ⟨a * v, torsion_mul hta htv, by rw [map_mul, ha, hv, mul_one], ?_⟩
  rw [smul_mul', hσv, ← mul_assoc, mul_comm (σ • a)]
  unfold c
  rw [inv_mul_cancel_right, mul_assoc]

end Groups

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

open IsLocalRing in
/-- Arithmetic Frobenius acts by the residue cardinality on each prime-to-`p` root of unity. -/
private theorem root_frobenius (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (hσ : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) σ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    {n : ℕ} (hn : 0 < n) (hp : (residueChar F).Coprime n)
    {x : SeparableClosure F} (hx : x ^ n = 1) : σ x = x ^ Nat.card 𝓀[F] := by
  have hu : IsUnit (n : fixedFieldIntegers F) := isUnit_natCast_fixedFieldIntegers
    ((residueChar_prime F).coprime_iff_not_dvd.mp hp)
  let y : inertiaFixedField F := ⟨x, mem_inertiaFixedField_of_pow_eq_one hu hx⟩
  have hyn : y ^ n = 1 := Subtype.ext hx
  let a : fixedFieldIntegers F :=
    ⟨y, (valuation_eq_one_of_pow_eq_one (fixedFieldValuation F) hn.ne' hyn).le⟩
  have han : a ^ n = 1 := Subtype.ext hyn
  have he : Unramified.integerAction F σ a = a ^ Nat.card 𝓀[F] := by
    apply fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq hu
    · rw [← map_pow, han, map_one]
    · rw [← pow_mul, mul_comm, pow_mul, han, one_pow]
    · change residue _ (GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut F
        (σ.restrictNormal (inertiaFixedField F)) a) = _
      rw [Unramified.restrict_arithmetic F σ hσ,
        (exists_fixedField_arithmeticFrobenius F).choose_spec.2 a, map_pow]
  have h := (Unramified.integerAction_coe F σ a).symm
  rw [he] at h
  exact h

/-- The geometric points are divisible and some power of Frobenius acts by a scalar
on all their prime-to-`p` torsion. -/
private theorem torus_points [CharZero F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (hσ : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) σ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    let A := affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))
    (∀ n : ℕ, 0 < n → ∀ x : A, ∃ y, y ^ n = x) ∧
      ∃ d m : ℕ, 0 < m ∧ (residueChar F).Coprime m ∧
        ∀ x : A, DiagramTorsion (residueChar F) x → σ ^ d • x = x ^ (m + 1) := by
  intro A
  have : IsAlgClosed (SeparableClosure F) := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨E, _, _, _, _, I, _, ⟨i⟩⟩ := torusFiniteGaloisSplitting F T.toGrp hT
  let j : E →ₐ[F] SeparableClosure F := IsSepClosed.lift
  let : Algebra E (SeparableClosure F) := j.toRingHom.toAlgebra
  let : IsScalarTower F E (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let e : A ≃* (I → (SeparableClosure F)ˣ) :=
    CocharacterSplitting.pointsEquiv (Z := T) (K := E) i (SeparableClosure F)
  constructor
  · intro n hn x
    have hr (k : I) : ∃ u : (SeparableClosure F)ˣ, u ^ n = e x k := by
      obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (e x k : SeparableClosure F) hn
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact (e x k).ne_zero (ha.symm.trans (zero_pow hn.ne'))
      exact ⟨Units.mk0 a ha0, Units.ext ha⟩
    choose y hy using hr
    refine ⟨e.symm y, e.injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply]
    exact funext hy
  · let d := Nat.card (E ≃ₐ[F] E)
    have hd : 0 < d := Nat.card_pos
    have hfix : (σ ^ d).restrictNormal E = 1 := by
      change AlgEquiv.restrictNormalHom E (σ ^ d) = 1
      rw [map_pow]
      exact pow_card_eq_one'
    let s : SeparableClosure F →ₐ[E] SeparableClosure F :=
      { (σ ^ d).toRingHom with
        commutes' := fun x => by
          change (σ ^ d) (algebraMap E (SeparableClosure F) x) = _
          rw [← AlgEquiv.restrictNormal_commutes, hfix]
          rfl }
    let q := Nat.card 𝓀[F]
    have hqd : 1 < q ^ d := Nat.one_lt_pow hd.ne' Finite.one_lt_card
    have hpq : residueChar F ∣ q := by
      apply ringChar.dvd
      let _ := Fintype.ofFinite 𝓀[F]
      rw [show q = Nat.card 𝓀[F] from rfl, Nat.card_eq_fintype_card]
      exact Nat.cast_card_eq_zero _
    refine ⟨d, q ^ d - 1, by omega, (residueChar_prime F).coprime_iff_not_dvd.mpr ?_, ?_⟩
    · intro h
      have hone := Nat.dvd_sub (dvd_pow hpq hd.ne') h
      rw [show q ^ d - (q ^ d - 1) = 1 by omega, Nat.dvd_one] at hone
      exact (residueChar_prime F).ne_one hone
    · rintro x ⟨n, hn, hp, hx⟩
      have hnat : e (σ ^ d • x) = fun k => Units.map s.toMonoidHom (e x k) :=
        CocharacterSplitting.pointsEquiv_naturality (Z := T) (K := E) i s x
      apply e.injective
      rw [hnat, map_pow, Nat.sub_add_cancel hqd.le]
      funext k
      apply Units.ext
      let z : SeparableClosure F := e x k
      have hzn : z ^ n = 1 := by
        have h : (e x k) ^ n = 1 := by
          change (e x ^ n) k = 1
          rw [← map_pow, hx, map_one, Pi.one_apply]
        exact congrArg Units.val h
      have hpow (l : ℕ) : (σ ^ l) z = z ^ (q ^ l) := by
        induction l with
        | zero => simp
        | succ l ih =>
          rw [pow_succ' σ, AlgEquiv.mul_apply, ih, map_pow, root_frobenius σ hσ hn hp hzn,
            ← pow_mul, pow_succ' q]
      exact hpow d

/-- Check the equation on Frobenius and inertia and use local constancy and a finite
unramified extension over which the integral point is defined. -/
private theorem extend_equation {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
    (M : IntegralModel ↥𝒪[F] F T.toGrp)
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (hσ : LocalGalois.SepClosed.absoluteResidueHom F (SeparableClosure F) σ =
      Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (z : TwistedConjugacy.Cocycle (SeparableClosure F ≃ₐ[F] SeparableClosure F)
      (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))
    (hz : IsLocallyConstant z.val) (hi : ∀ i : separableInertia F, z.val i.val = 1)
    {ρ : affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))}
    (hρ : ρ ∈ unramifiedUnit M) (he : σ • ρ = z.val σ * ρ)
    (g : SeparableClosure F ≃ₐ[F] SeparableClosure F) : g • ρ = z.val g * ρ := by
  obtain ⟨E, _, _, hE, hρE⟩ := exists_finite_definedOver M hρ
  have hp (n : ℕ) (i : SeparableClosure F ≃ₐ[F] SeparableClosure F) (hi' : i ∈ separableInertia F) :
      (σ ^ n * i) • ρ = z.val (σ ^ n * i) * ρ := by
    induction n with
    | zero =>
      rw [pow_zero, one_mul, hi ⟨i, hi'⟩, one_mul]
      have hfix : ∀ x ∈ E, i x = (1 : SeparableClosure F ≃ₐ[F] SeparableClosure F) x :=
        fun x hx => (mem_inertiaFixedField_iff F x).mp (hE hx) i hi'
      rw [smul_eq_smul_of_definedOver hρE hfix, one_smul]
    | succ n ih =>
      rw [pow_succ', mul_assoc, mul_smul, ih, smul_mul', he, z.property σ (σ ^ n * i),
        ← mul_assoc, mul_comm (σ • z.val (σ ^ n * i))]
  have ho := E.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : SeparableClosure F ≃ₐ[F] SeparableClosure F => g⁻¹ * τ) from
      continuous_const.mul continuous_id)
  obtain ⟨τ, ⟨ht, hzτ⟩, n, i, hi', rfl⟩ :=
    (FrobeniusDegrees.powers_dense F (SeparableClosure F) σ hσ).inter_open_nonempty _
      (ho.inter (hz.isOpen_fiber (z.val g))) ⟨g, by simp, rfl⟩
  have hagree : ∀ x ∈ E, (σ ^ n * i) x = g x := fun x hx =>
    g.symm_apply_eq.mp ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht x hx)
  change z.val (σ ^ n * i) = z.val g at hzτ
  rw [← smul_eq_smul_of_definedOver hρE hagree, hp n i hi', hzτ]

end Local

end DiagramTorsionLift

open DiagramTorsionLift in
/-- Lift a twisted quotient point to prime-to-`p` torsion in the unramified integral subgroup. -/
theorem diagramTorsionLift : DiagramTorsionLiftStatement.{u} := by
  intro F _ _ _ _ _ T H hT _ M hM θ π A Γ f τ hsurj hker z hz hi ht b hb he
  obtain ⟨σ, hσ⟩ := LocalGalois.SepClosed.absoluteResidueHom_surjective F (SeparableClosure F)
    (Galois.FiniteField.arithmeticFrobenius 𝓀[F])
  obtain ⟨hdiv, d, m, hm, hpm, hact⟩ := torus_points T hT σ hσ
  have hf (x : affinePoints T.toGrp A) : f (σ • x) = σ • f x :=
    (DFunLike.congr_fun
      (affinePointsTarget_naturality T.toGrp π (CommAlgCat.ofHom σ.toAlgHom)) x).symm
  obtain ⟨ρ, hρ, hfρ, heρ⟩ := DiagramTorsionLift.lift f τ σ hf hsurj hker hdiv hm hpm hact
    (ht σ) hb (he σ)
  have hG := hT.isConnectedReductive_of_fieldSplitting
  have : IsAffineHom T.toGrp.X.hom := hG.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : Smooth T.toGrp.X.hom := hG.smooth
  have hu : ρ ∈ unramifiedUnit M := by
    obtain ⟨r, hr, hpr, hρr⟩ := hρ
    exact unramifiedCentralTorsion F T.toGrp hG M hM ρ
      (Subgroup.mem_center_iff.mpr fun x => mul_comm x ρ) r hr hpr hρr
  exact ⟨ρ, hu, hρ, hfρ, extend_equation (T := T) M σ hσ z hz hi hu heρ⟩

end Langlands.Endoscopy.Weighted
