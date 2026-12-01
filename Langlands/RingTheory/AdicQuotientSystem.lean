import Langlands.AnthropicFLT.Definitions.Def_AdicCompletionLocalRing
import Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Compatible isomorphisms of quotients by powers of ideals and adic completions -/

noncomputable section

open IsLocalRing

namespace Langlands.RingTheory

variable (R : Type*) [CommRing R] {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- A family of `R`-algebra isomorphisms `A ⧸ I ^ n ≃ₐ[R] B ⧸ J ^ n`, compatible with the
reduction maps `A ⧸ I ^ n → A ⧸ I ^ m` and `B ⧸ J ^ n → B ⧸ J ^ m` for `m ≤ n`. -/
structure QuotientPowEquiv (I : Ideal A) (J : Ideal B) where
  /-- The isomorphism at level `n`. -/
  equiv : ∀ n : ℕ, (A ⧸ I ^ n) ≃ₐ[R] (B ⧸ J ^ n)
  /-- Compatibility with the reduction maps. -/
  compat : ∀ {m n : ℕ} (h : m ≤ n) (x : A ⧸ I ^ n),
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (equiv n x) =
      equiv m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x)

namespace QuotientPowEquiv

variable {R} {I : Ideal A} {J : Ideal B} {L : Ideal C}

/-- The identity system. -/
def refl (I : Ideal A) : QuotientPowEquiv R I I where
  equiv _ := AlgEquiv.refl
  compat _ _ := rfl

/-- The inverse system. -/
def symm (φ : QuotientPowEquiv R I J) : QuotientPowEquiv R J I where
  equiv n := (φ.equiv n).symm
  compat {m n} h x := by
    apply (φ.equiv m).injective
    obtain ⟨y, rfl⟩ := (φ.equiv n).surjective x
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.apply_symm_apply]
    exact (φ.compat h y).symm

/-- The composite system. -/
def trans (φ : QuotientPowEquiv R I J) (ψ : QuotientPowEquiv R J L) :
    QuotientPowEquiv R I L where
  equiv n := (φ.equiv n).trans (ψ.equiv n)
  compat {m n} h x := by
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, ψ.compat h, φ.compat h]

/-- Equal ideals give the identity system. -/
def ofEq {I I' : Ideal A} (h : I = I') : QuotientPowEquiv R I I' where
  equiv n := Ideal.quotientEquivAlgOfEq R (congrArg (· ^ n) h)
  compat _ x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

/-- If `f` carries `I` onto `J`, it carries `I ^ n` into `J ^ n`. -/
lemma pow_le_comap_pow_of_map_eq (f : A →ₐ[R] B) (hIJ : I.map f = J) (n : ℕ) :
    I ^ n ≤ (J ^ n).comap f := by
  subst hIJ
  rw [← Ideal.map_pow]
  exact Ideal.le_comap_map

/-- The map `A ⧸ I ^ n → B ⧸ J ^ n` induced by an `R`-algebra homomorphism carrying `I`
onto `J`. -/
def quotientPowMap (f : A →ₐ[R] B) (hIJ : I.map f = J) (n : ℕ) :
    A ⧸ I ^ n →ₐ[R] B ⧸ J ^ n :=
  Ideal.quotientMapₐ (J ^ n) f (pow_le_comap_pow_of_map_eq f hIJ n)

@[simp]
lemma quotientPowMap_mk (f : A →ₐ[R] B) (hIJ : I.map f = J) (n : ℕ) (x : A) :
    quotientPowMap f hIJ n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) :=
  rfl

/-- An `R`-algebra homomorphism carrying `I` onto `J` and inducing bijections
`A ⧸ I ^ n → B ⧸ J ^ n` gives a compatible system. -/
def ofBijective (f : A →ₐ[R] B) (hIJ : I.map f = J)
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f hIJ n)) :
    QuotientPowEquiv R I J where
  equiv n := AlgEquiv.ofBijective (quotientPowMap f hIJ n) (hbij n)
  compat _ x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

@[simp]
lemma ofBijective_equiv_mk (f : A →ₐ[R] B) (hIJ : I.map f = J)
    (hbij : ∀ n : ℕ, Function.Bijective (quotientPowMap f hIJ n)) (n : ℕ) (x : A) :
    (ofBijective f hIJ hbij).equiv n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (f x) :=
  rfl

/-- An `R`-algebra isomorphism `e` gives the system of `I` and `I.map e`. -/
def ofAlgEquiv (e : A ≃ₐ[R] B) (I : Ideal A) : QuotientPowEquiv R I (I.map e) where
  equiv n := Ideal.quotientEquivAlg (I ^ n) ((I.map e) ^ n) e (by rw [Ideal.map_pow]; rfl)
  compat _ x := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl

@[simp]
lemma ofAlgEquiv_equiv_mk (e : A ≃ₐ[R] B) (I : Ideal A) (n : ℕ) (x : A) :
    (ofAlgEquiv e I).equiv n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (e x) :=
  rfl

/-- The levels of a compatible system composed with the evaluations of the completion form
a compatible family. -/
lemma compat_evalₐ (φ : QuotientPowEquiv R I J) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h)).comp ((φ.equiv n).toAlgHom.comp
      ((AdicCompletion.evalₐ I n).restrictScalars R)) =
      (φ.equiv m).toAlgHom.comp ((AdicCompletion.evalₐ I m).restrictScalars R) := by
  ext x
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (φ.equiv n
    (AdicCompletion.evalₐ I n x)) = φ.equiv m (AdicCompletion.evalₐ I m x)
  rw [φ.compat h, Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion.factor_evalₐ I h]

/-- The homomorphism of adic completions induced by a compatible system. -/
def adicCompletionMap (φ : QuotientPowEquiv R I J) :
    AdicCompletion I A →ₐ[R] AdicCompletion J B :=
  AdicCompletion.liftAlgHom J (fun n ↦ (φ.equiv n).toAlgHom.comp
    ((AdicCompletion.evalₐ I n).restrictScalars R)) fun h ↦ φ.compat_evalₐ h

@[simp]
lemma evalₐ_adicCompletionMap (φ : QuotientPowEquiv R I J) (n : ℕ)
    (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (φ.adicCompletionMap x) =
      φ.equiv n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftAlgHom J _ (fun h ↦ φ.compat_evalₐ h) n x

/-- An `R`-algebra isomorphism `e` carrying `I` onto `J` gives the system of `I` and `J`. -/
def ofAlgEquivOfMapEq (e : A ≃ₐ[R] B) (I : Ideal A) (J : Ideal B) (h : I.map e = J) :
    QuotientPowEquiv R I J :=
  (ofAlgEquiv e I).trans (ofEq h)

/-- A compatible system gives an isomorphism of adic completions. -/
def adicCompletionEquiv (φ : QuotientPowEquiv R I J) :
    AdicCompletion I A ≃ₐ[R] AdicCompletion J B :=
  Langlands.CommutativeAlgebra.FormallySmoothLocalCompletion.adicCompletionAlgEquiv I J φ.equiv φ.compat

@[simp]
lemma evalₐ_adicCompletionEquiv (φ : QuotientPowEquiv R I J) (n : ℕ)
    (x : AdicCompletion I A) :
    AdicCompletion.evalₐ J n (φ.adicCompletionEquiv x) =
      φ.equiv n (AdicCompletion.evalₐ I n x) :=
  φ.evalₐ_adicCompletionMap n x

/-- A compatible system with an adically complete target gives an isomorphism of the
completion of the source with the target. -/
def completeEquiv (φ : QuotientPowEquiv R I J) [IsAdicComplete J B] :
    AdicCompletion I A ≃ₐ[R] B :=
  φ.adicCompletionEquiv.trans ((AdicCompletion.ofAlgEquiv J).restrictScalars R).symm

section BaseChange

open scoped TensorProduct

variable (S : Type*) [CommRing S] [Algebra R S]

variable (R) in
/-- `(S ⊗[R] A) ⧸ (I S ⊗ A) ^ n ≃ₐ[S] S ⊗[R] (A ⧸ I ^ n)`. -/
def tensorQuotientPowEquiv (I : Ideal A) (n : ℕ) :
    ((S ⊗[R] A) ⧸ (Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) I) ^ n)
      ≃ₐ[S]
      S ⊗[R] (A ⧸ I ^ n) :=
  (Ideal.quotientEquivAlgOfEq S (Ideal.map_pow _ I n).symm).trans
    (Algebra.TensorProduct.tensorQuotientEquiv (R := R) S A S (I ^ n)).symm

variable (R) in
@[simp]
lemma tensorQuotientPowEquiv_mk_tmul (I : Ideal A) (n : ℕ) (s : S) (a : A) :
    tensorQuotientPowEquiv R S I n (Ideal.Quotient.mk _ (s ⊗ₜ a)) =
      s ⊗ₜ Ideal.Quotient.mk _ a :=
  rfl

variable (R) in
@[simp]
lemma tensorQuotientPowEquiv_symm_tmul_mk (I : Ideal A) (n : ℕ) (s : S) (a : A) :
    (tensorQuotientPowEquiv R S I n).symm (s ⊗ₜ Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (s ⊗ₜ a) :=
  rfl

/-- Base change of a compatible system along `R → S`. -/
def baseChange (φ : QuotientPowEquiv R I J) :
    QuotientPowEquiv S (Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[R] S ⊗[R] A) I)
      (Ideal.map (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B) J) where
  equiv n := (tensorQuotientPowEquiv R S I n).trans
    ((Algebra.TensorProduct.congr AlgEquiv.refl (φ.equiv n)).trans
      (tensorQuotientPowEquiv R S J n).symm)
  compat {m n} h x := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction t using TensorProduct.inductionOn with
    | tmul s a =>
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (φ.equiv n (Ideal.Quotient.mk _ a))
      have hm : φ.equiv m (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b := by
        rw [← Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right h) a, ← φ.compat h, ← hb]
        rfl
      change Ideal.Quotient.factor _ ((tensorQuotientPowEquiv R S J n).symm
          (s ⊗ₜ φ.equiv n (Ideal.Quotient.mk _ a))) =
        (tensorQuotientPowEquiv R S J m).symm (s ⊗ₜ φ.equiv m (Ideal.Quotient.mk _ a))
      rw [hm, ← hb, tensorQuotientPowEquiv_symm_tmul_mk, tensorQuotientPowEquiv_symm_tmul_mk]
      rfl
    | add t₁ t₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]

end BaseChange

section Localization

variable (p : Ideal A) [p.IsMaximal] (Aₚ : Type*) [CommRing Aₚ] [Algebra A Aₚ]
  [IsLocalization.AtPrime Aₚ p] [IsLocalRing Aₚ] [Algebra R Aₚ] [IsScalarTower R A Aₚ]

/-- The system of a maximal ideal and the maximal ideal of the localization at it. -/
def ofLocalization : QuotientPowEquiv R p (maximalIdeal Aₚ) :=
  ofBijective (IsScalarTower.toAlgHom R A Aₚ)
    (IsLocalization.AtPrime.map_eq_maximalIdeal p Aₚ) fun n ↦ by
      convert (IsLocalization.AtPrime.equivQuotMaximalIdealPow p Aₚ n).bijective using 1
      ext x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl

end Localization

section Completion

variable (O : Type*) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [Algebra R O]

omit [IsLocalRing O] [IsNoetherianRing O] in
/-- For a finitely generated ideal `I`, the kernel of the evaluation of the `I`-adic
completion at level `n` is the `n`-th power of the extension of `I`. -/
lemma ker_evalₐ_eq_pow {I : Ideal O} (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n) =
      (I.map (algebraMap O (AdicCompletion I O))) ^ n := by
  simpa only [Ideal.map_pow] using AdicCompletion.ker_evalₐ_eq_map_powFLT I hI n

/-- The system of the maximal ideal of a noetherian local ring and the maximal ideal of
its completion. -/
def ofAdicCompletion :
    QuotientPowEquiv R (maximalIdeal O)
      (maximalIdeal (AdicCompletion (maximalIdeal O) O)) :=
  ofBijective (IsScalarTower.toAlgHom R O (AdicCompletion (maximalIdeal O) O))
    (by rw [AdicCompletion.maximalIdeal_eq_map (R := O)]; rfl) fun n ↦ by
      have hker := ker_evalₐ_eq_pow O (maximalIdeal O).fg_of_isNoetherianRing n
      rw [← AdicCompletion.maximalIdeal_eq_map] at hker
      constructor
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        rw [quotientPowMap_mk, quotientPowMap_mk, Ideal.Quotient.eq, ← map_sub, ← hker,
          RingHom.mem_ker] at hxy
        simpa [AdicCompletion.algebraMap_apply, Ideal.Quotient.eq, sub_eq_zero] using hxy
      · intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal O) n y)
        refine ⟨Ideal.Quotient.mk _ a, ?_⟩
        rw [quotientPowMap_mk, Ideal.Quotient.eq, ← hker, RingHom.mem_ker, map_sub]
        simp [AdicCompletion.algebraMap_apply, ha]

end Completion

end QuotientPowEquiv

end Langlands.RingTheory
