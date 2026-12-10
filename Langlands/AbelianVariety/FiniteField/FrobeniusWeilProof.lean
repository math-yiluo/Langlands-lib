import Langlands.AbelianVariety.FiniteField.FrobeniusWeilStatement
import Langlands.AbelianVariety.FiniteField.FrobeniusAlgebra
import Langlands.AbelianVariety.TateModuleBridge
import Langlands.AbelianVariety.RosatiTracePositivity
import Langlands.AbelianVariety.MumfordPullbackRelation
import Langlands.AbelianVariety.FrobeniusLineBundle
import Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof
import Langlands.AbelianScheme.RationalBaseChangeFaithfulness
import Langlands.AbelianScheme.HomFiniteFreeFieldProof
import Langlands.AbelianScheme.LocalIsogenyRationalInverse
import Langlands.AlgebraicGeometry.Picard.FieldBaseChangeAmpleProof
import Langlands.AlgebraicGeometry.Picard.Functor
import Langlands.AlgebraicGeometry.Picard.FieldDualSchemeMapAdditivityProof
import Langlands.AlgebraicGeometry.Picard.RosatiAlgebraLawsProof
import Langlands.AbelianScheme.PolarizedEtaleDescent.PolarizationDescent

/-! # Weil's theorem for the Frobenius of an abelian variety over a finite field

Mumford, *Abelian Varieties*, 2nd ed. (1974), §21, printed pp. 192 and 203–206. The
Frobenius `π` of an abelian variety over `𝔽_q` satisfies `π^† = q π⁻¹` for the Rosati
involution of a polarization, and the Rosati involution is positive. Hence every complex
root of the minimal polynomial of `π` over `ℚ` is a `q`-Weil number. The positivity is used
over an algebraic closure of the base field, so the Frobenius is first moved there by
rational base change.
-/

noncomputable section

universe u

open Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.AbelianVariety.FrobeniusWeil

section Weil

/-- An element integral over `ℤ` all of whose minimal-polynomial roots have `|z|² = q`
has only `q`-Weil numbers of weight one as roots of its rational minimal polynomial. -/
theorem isWeilQNumber_of_normSq {E : Type*} [Ring E] [Algebra ℚ E] {π : E}
    (hπ : IsIntegral ℤ π) (q : ℕ)
    (hroots : ∀ z : ℂ, aeval z (minpoly ℚ π) = 0 → Complex.normSq z = q)
    {z : ℂ} (hz : aeval z (minpoly ℚ π) = 0) : IsWeilQNumber q z := by
  obtain ⟨P, hPm, hP⟩ := hπ
  have hdvd : minpoly ℚ π ∣ P.map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ π (by rw [aeval_map_algebraMap, aeval_def]; exact hP)
  have hzP : aeval z P = 0 := by
    obtain ⟨g, hg⟩ := hdvd
    rw [← aeval_map_algebraMap ℚ, hg, map_mul, hz, zero_mul]
  have hzint : IsIntegral ℤ z := ⟨P, hPm, by rw [← aeval_def]; exact hzP⟩
  refine ⟨hzint, isWeilNumber_iff.mpr ⟨hzint.tower_top, fun y hy => ?_⟩⟩
  have hy' : aeval y (minpoly ℚ z) = 0 := by
    rw [aeval_def]
    exact (mem_roots_map (minpoly.ne_zero hzint.tower_top)).mp hy
  have hyπ : aeval y (minpoly ℚ π) = 0 := by
    obtain ⟨g, hg⟩ := minpoly.dvd ℚ z hz
    rw [hg, map_mul, hy', zero_mul]
  rw [Complex.norm_def, hroots y hyπ, Real.sqrt_eq_rpow]

/-- Integrality over `ℤ` is preserved by ring homomorphisms. -/
theorem isIntegral_int_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) {x : R}
    (hx : IsIntegral ℤ x) : IsIntegral ℤ (f x) :=
  hx.map f.toIntAlgHom

/-- An element integral over `ℤ` is integral over `ℚ`. -/
theorem isIntegral_rat_of_int {E : Type*} [Ring E] [Algebra ℚ E] {x : E}
    (hx : IsIntegral ℤ x) : IsIntegral ℚ x :=
  hx.tower_top

/-- Two `ℤ`-algebra structures on a ring give the same integrality predicate. -/
theorem isIntegral_int_iff {E : Type*} [Ring E] (i₁ i₂ : Algebra ℤ E) (x : E) :
    @IsIntegral ℤ E _ _ i₁ x ↔ @IsIntegral ℤ E _ _ i₂ x := by
  rw [Subsingleton.elim i₁ i₂]

end Weil

section Bridge

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]

/-- Endomorphisms of the commutative group scheme underlying an abelian variety are the
endomorphisms of the associated abelian scheme. -/
def endToAbelianScheme :
    CommGroupScheme.End (commGroupScheme A) →+* CategoryTheory.End (toAbelianScheme A) where
  toFun f := CategoryTheory.End.of (X := toAbelianScheme A) f.asHom
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- A ring homomorphism is `ℤ`-linear for any `ℤ`-algebra structures on its source and
target. -/
def intAlgHomOfRingHom {R S : Type*} [Ring R] [Ring S] [Algebra ℤ R] [Algebra ℤ S]
    (f : R →+* S) : R →ₐ[ℤ] S where
  toRingHom := f
  commutes' n := by
    change (f.comp (algebraMap ℤ R)) n = algebraMap ℤ S n
    rw [RingHom.ext_int (f.comp (algebraMap ℤ R)) (algebraMap ℤ S)]

/-- The same identification, as an additive equivalence onto the morphism group. -/
def endHomEquiv :
    CommGroupScheme.End (commGroupScheme A) ≃ₗ[ℤ] (toAbelianScheme A ⟶ toAbelianScheme A) where
  toFun f := f.asHom
  invFun g := CategoryTheory.End.of g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The rational endomorphism algebra of an abelian variety maps to the rational
endomorphism algebra of the corresponding abelian scheme. -/
def end0ToAbelianScheme : End0 A →ₐ[ℚ] AbelianScheme.End0 (toAbelianScheme A) :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ _)
    (intAlgHomOfRingHom
      ((Rationalization.ofEnd (toAbelianScheme A)).comp (endToAbelianScheme A)))
    (fun q _ => Algebra.commutes q _)

theorem end0ToAbelianScheme_apply (x : End0 A) :
    end0ToAbelianScheme A x =
      CategoryTheory.End.of (LinearMap.lTensor ℚ (endHomEquiv A).toLinearMap x) := by
  induction x using TensorProduct.inductionOn with
  | tmul q f =>
    refine (Algebra.TensorProduct.lift_tmul (Algebra.ofId ℚ _)
      (intAlgHomOfRingHom
        ((Rationalization.ofEnd (toAbelianScheme A)).comp (endToAbelianScheme A)))
      (fun q _ => Algebra.commutes q _) q f).trans ?_
    rw [Algebra.ofId_apply, Rationalization.algebraMap_eq]
    change Rationalization.endTensor _ q 1 *
      Rationalization.endTensor _ 1 (endToAbelianScheme A f) = _
    rw [Rationalization.end_mul_tmul, mul_one, one_mul]
    rfl
  | add x y hx hy =>
    rw [map_add, hx, hy, map_add]
    rfl

theorem end0ToAbelianScheme_injective : Function.Injective (end0ToAbelianScheme A) := by
  intro x y h
  rw [end0ToAbelianScheme_apply, end0ToAbelianScheme_apply] at h
  exact (LinearEquiv.lTensor ℚ (endHomEquiv A)).injective (congrArg CategoryTheory.End.asHom h)

theorem end0ToAbelianScheme_frobenius0 [Finite k] :
    end0ToAbelianScheme A (frobenius0 A) =
      Rationalization.ofEnd (toAbelianScheme A)
        (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)) := by
  rw [end0ToAbelianScheme_apply]
  rfl

/-- The image of Frobenius is integral over `ℤ`, as the endomorphism group of an abelian
variety over a field is finitely generated. -/
theorem isIntegral_frobenius [Finite k] :
    @IsIntegral ℤ _ _ _ (Ring.toIntAlgebra _) (Rationalization.ofEnd (toAbelianScheme A)
        (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A))) := by
  have : Module.Finite ℤ (toAbelianScheme A ⟶ toAbelianScheme A) :=
    (AbelianScheme.homFiniteFreeField k (toAbelianScheme A) (toAbelianScheme A)).2
  have : Module.Finite ℤ (CategoryTheory.End (toAbelianScheme A)) :=
    Module.Finite.of_surjective
      ({ toFun := CategoryTheory.End.of
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        (toAbelianScheme A ⟶ toAbelianScheme A) →ₗ[ℤ] CategoryTheory.End (toAbelianScheme A))
      (fun x => ⟨x.asHom, rfl⟩)
  have hfin : IsIntegral ℤ (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)) :=
    IsIntegral.of_finite ℤ _
  exact isIntegral_int_map _ ((isIntegral_int_iff _ _ _).1 hfin)

end Bridge

section Positivity

open AbelianScheme AbelianScheme.Rosati AlgebraicGeometry.Picard
open AbelianScheme.SurjectiveHomQuasiSection

/-- Over a field, `2` or `3` is a prime invertible in the field. -/
theorem exists_prime_ne_zero (K : Type*) [Field K] :
    ∃ ℓ : ℕ, ∃ _ : Fact ℓ.Prime, (ℓ : K) ≠ 0 := by
  by_cases h2 : (2 : K) = 0
  · refine ⟨3, Nat.fact_prime_three, ?_⟩
    have h3 : ((3 : ℕ) : K) = 2 + 1 := by norm_num
    rw [h3, h2, zero_add]
    exact one_ne_zero
  · exact ⟨2, Nat.fact_prime_two, by exact_mod_cast h2⟩

/-- The `ℓ`-adic trace on rational endomorphisms at the algebraic closure, as a `ℚ`-linear
map. -/
def closureTraceLinear {K : Type u} [Field K] (A : AbelianScheme (Spec (.of K)))
    (ℓ : ℕ) [Fact ℓ.Prime] : AbelianScheme.End0 A →ₗ[ℚ] ℚ_[ℓ] where
  toFun := RosatiTrace.closureTrace A ℓ
  map_add' := RosatiTrace.closureTrace_add A ℓ
  map_smul' q a := by
    rw [RosatiTrace.closureTrace_smul, RingHom.id_apply, Algebra.smul_def]

end Positivity

section FrobeniusRelation

open AbelianScheme AbelianScheme.Rosati AlgebraicGeometry.Picard
open AbelianScheme.SurjectiveHomQuasiSection

variable {k : Type u} [Field k] [Finite k] (A : Over (Spec (.of k))) [GrpObj A]
  [IsAbelianVariety A] {K : Type u} [Field K] (b : Spec (.of K) ⟶ Spec (.of k))

/-- The base change along `Spec K ⟶ Spec k` of the Frobenius endomorphism of `A`. -/
def frobeniusBaseChange :
    CategoryTheory.End ((AbelianScheme.baseChange b).obj (toAbelianScheme A)) :=
  CategoryTheory.End.of ((AbelianScheme.baseChange b).map
    (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)).asHom)

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a line bundle back along the Frobenius of `A` multiplies its class by `q = #k`. -/
theorem classOf_pullback_frobenius (L : LineBundle (toAbelianScheme A).X.left) :
    ((LineBundle.pullback (AbelianScheme.hom
      (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)).asHom)).obj L).classOf =
      Nat.card k • L.classOf := by
  have hF : AbelianScheme.hom
      (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)).asHom =
      (toAbelianScheme A).X.left.iterateFrobenius FiniteField.ringChar_prime
        A.hom.natCast_ringChar_eq_zero (Nat.log (ringChar k) (Nat.card k) * 1) := rfl
  obtain ⟨i⟩ := FrobeniusLineBundle.nonempty_pullback_iterateFrobenius_iso
    (toAbelianScheme A).X.left FiniteField.ringChar_prime A.hom.natCast_ringChar_eq_zero
    (Nat.log (ringChar k) (Nat.card k) * 1) L
  have hq : ringChar k ^ (Nat.log (ringChar k) (Nat.card k) * 1) = Nat.card k := by
    rw [mul_one, FiniteField.ringChar_pow_log_card]
  rw [← hq, ← MumfordPicardClass.classOf_powLineBundle prerequisites.preservation,
    LineBundle.classOf_eq_iff, hF]
  exact ⟨i⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back along the base-changed Frobenius multiplies by `q` the class of every line
bundle pulled back from `A`. -/
theorem classOf_pullback_frobeniusBaseChange (L : LineBundle (toAbelianScheme A).X.left)
    (LK : LineBundle ((AbelianScheme.baseChange b).obj (toAbelianScheme A)).X.left)
    (hLK : LK = (LineBundle.pullback (Limits.pullback.fst (toAbelianScheme A).X.hom b)).obj L) :
    ((LineBundle.pullback (AbelianScheme.hom (frobeniusBaseChange A b).asHom)).obj
      LK).classOf = Nat.card k • LK.classOf := by
  unfold frobeniusBaseChange
  rw [hLK, ← Group.pullback_lineBundle_classOf, ← Group.pullback_lineBundle_classOf,
    ← AddMonoidHom.comp_apply, ← Group.pullback_comp,
    PolarizedEtaleDescent.hom_baseChangeMap_fst, Group.pullback_comp,
    AddMonoidHom.comp_apply, Group.pullback_lineBundle_classOf, classOf_pullback_frobenius,
    map_nsmul]

/-- Rational base change carries the image of `frobenius0 A` to the base-changed Frobenius. -/
theorem rationalBaseChangeEnd_frobenius0 :
    rationalBaseChangeEnd b (toAbelianScheme A) (end0ToAbelianScheme A (frobenius0 A)) =
      Rationalization.ofEnd _ (frobeniusBaseChange A b) := by
  rw [end0ToAbelianScheme_frobenius0, rationalBaseChangeEnd_ofEnd]
  rfl

/-- The base-changed Frobenius is integral over `ℤ` in the rational endomorphism algebra. -/
theorem isIntegral_frobeniusBaseChange :
    @IsIntegral ℤ _ _ _ (Ring.toIntAlgebra _)
      (Rationalization.ofEnd _ (frobeniusBaseChange A b)) := by
  have h : @IsIntegral ℤ _ _ _ (Ring.toIntAlgebra _)
      (rationalBaseChangeEnd b (toAbelianScheme A) (Rationalization.ofEnd (toAbelianScheme A)
        (CategoryTheory.End.of (X := toAbelianScheme A) (frobenius A)))) :=
    isIntegral_int_map (rationalBaseChangeEnd b (toAbelianScheme A)).toRingHom
      (isIntegral_frobenius A)
  rw [rationalBaseChangeEnd_ofEnd] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- **The relation `π^† = q π⁻¹`.** Let `λ` be the Mumford homomorphism of a line bundle on the
base change of `A` to a field `K` that is pulled back from `A`, and suppose `λ` is invertible in
the rational category. For the Rosati involution `†` of `λ`, the base-changed Frobenius `π`
satisfies `π^† π = q`; it is a unit, and `π^† = q π⁻¹`. -/
theorem involution_frobeniusBaseChange (P : Prerequisites.{u})
    (W : DualData ((AbelianScheme.baseChange b).obj (toAbelianScheme A)))
    (hadd : W.Additivity P) (L : LineBundle (toAbelianScheme A).X.left)
    (d : MumfordData P ((AbelianScheme.baseChange b).obj (toAbelianScheme A)))
    (hd : d.L = (LineBundle.pullback (Limits.pullback.fst (toAbelianScheme A).X.hom b)).obj L)
    [HasRationalInverse P W (d.hom W)] :
    involution P W hadd (d.hom W) (Rationalization.ofEnd _ (frobeniusBaseChange A b)) *
        Rationalization.ofEnd _ (frobeniusBaseChange A b) = algebraMap ℚ _ (Nat.card k) ∧
      IsUnit (Rationalization.ofEnd _ (frobeniusBaseChange A b)) ∧
      involution P W hadd (d.hom W) (Rationalization.ofEnd _ (frobeniusBaseChange A b)) =
        (Nat.card k : ℚ) • Ring.inverse (Rationalization.ofEnd _ (frobeniusBaseChange A b)) := by
  have : IsIso ((rationalization (Scheme.Spec.obj (Opposite.op (CommRingCat.of K)))).map
      (d.hom W)) := ‹HasRationalInverse P W (d.hom W)›
  have hcl : ((LineBundle.pullback (AbelianScheme.hom (frobeniusBaseChange A b).asHom)).obj
      d.L).classOf = Nat.card k • d.L.classOf :=
    classOf_pullback_frobeniusBaseChange A b L d.L hd
  exact ⟨MumfordPullbackRelation.involution_mul_self_eq_natCast P K _ W (d.hom W) hadd d.L
      d.baseInverse d.baseEvaluation d.inverse d.evaluation rfl (frobeniusBaseChange A b).asHom
      (Nat.card k) hcl,
    MumfordPullbackRelation.involution_eq_smul_inverse P K _ W (d.hom W) hadd d.L
      d.baseInverse d.baseEvaluation d.inverse d.evaluation rfl (frobeniusBaseChange A b).asHom
      (Nat.card k) Nat.card_pos.ne' hcl
      (isIntegral_rat_of_int (isIntegral_frobeniusBaseChange A b))⟩

end FrobeniusRelation

end Langlands.AbelianVariety.FrobeniusWeil

namespace Langlands.AbelianVariety

open AbelianScheme AbelianScheme.Rosati AlgebraicGeometry.Picard
open AbelianScheme.SurjectiveHomQuasiSection FrobeniusWeil

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- **Weil's theorem** for the Frobenius of an abelian variety over a finite field. -/
theorem abelianVarietyFrobeniusWeil : AbelianVarietyFrobeniusWeilStatement.{u} := by
  intro k _ _ A _ _ z hz
  let P : Prerequisites.{u} := prerequisites
  let A' := toAbelianScheme A
  let K := AlgebraicClosure k
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let AK := (AbelianScheme.baseChange b).obj A'
  -- Transport Frobenius to the rational endomorphism algebra over the algebraic closure.
  let e0 : End0 A →ₐ[ℚ] AbelianScheme.End0 AK :=
    (rationalBaseChangeEnd b A').comp (end0ToAbelianScheme A)
  have hbc : Function.Injective (rationalBaseChangeEnd b A') := by
    intro x y h
    apply CategoryTheory.End.ext
    exact rationalBaseChangeIsFaithful_field b A' A' (congrArg CategoryTheory.End.asHom h)
  have he0 : Function.Injective e0 := fun x y h => end0ToAbelianScheme_injective A (hbc h)
  have hmin : minpoly ℚ (frobenius0 A) =
      minpoly ℚ (Rationalization.ofEnd _ (frobeniusBaseChange A b)) := by
    rw [← rationalBaseChangeEnd_frobenius0 A b]
    exact (minpoly.algHom_eq e0 he0 (frobenius0 A)).symm
  rw [hmin] at hz
  refine isWeilQNumber_of_normSq (isIntegral_frobeniusBaseChange A b) (Nat.card k)
    (fun w hw => ?_) hz
  -- Rosati data over the algebraic closure, from an ample line bundle on `A`.
  obtain ⟨d0⟩ := nonempty_mumfordData P A'
  let LK : LineBundle AK.X.left :=
    (LineBundle.pullback (Limits.pullback.fst A'.X.hom b)).obj d0.L
  have hLK : LK.IsAmple := fieldBaseChangeAmple k K b A'.X.left A'.X.hom d0.L d0.isAmple
  let B := (LineBundle.pullback (unitSection AK)).obj LK
  let N := (RigidifiedLineBundle.forget _).obj
    (LineBundle.normalize P.preservation AK.X.hom (unitSection AK) (unitSection_comp AK) LK
      B.inverse B.tensorInverseIso)
  let d : MumfordData P AK := ⟨LK, hLK, B.inverse, B.tensorInverseIso, N.inverse,
    N.tensorInverseIso⟩
  let W := dualData AK
  let lam := d.hom W
  have hadd : W.Additivity P :=
    fieldDualSchemeMapAdditivity P.preservation P.stability K AK AK W.hasDual W.hasDual
  -- The rational inverse of `lam`, stated for both spellings of the base scheme.
  have hinv : IsIso ((rationalization (Spec (.of K))).map lam) :=
    IsIsogeny.isIso_rationalization_of_localRing (MumfordData.isIsogeny P d W)
  have : IsIso ((rationalization (Scheme.Spec.obj (Opposite.op (CommRingCat.of K)))).map lam) :=
    hinv
  have hpres : AmpleMumfordIsogeny.AmpleMumfordPresentation P K AK W lam :=
    ⟨d.L, d.baseInverse, d.baseEvaluation, d.inverse, d.evaluation, d.isAmple, rfl⟩
  obtain ⟨hrel, -, -⟩ := involution_frobeniusBaseChange A b P W hadd d0.L d rfl
  obtain ⟨ℓ, _, hℓ⟩ := exists_prime_ne_zero K
  have h := PositiveFormSimilitude.normSq_eq_of_involution_mul_self
    (involution P W hadd lam) (involution_mul P W hadd lam) (closureTraceLinear AK ℓ)
    (fun a ha => RosatiTrace.trace_involution_mul_self_pos P K AK W hadd lam ℓ hℓ hpres a ha)
    (isIntegral_rat_of_int (isIntegral_frobeniusBaseChange A b)) hrel hw
  rw [h]
  push_cast
  rfl

end Langlands.AbelianVariety
