import Langlands.Shimura.Unitary.KottwitzSphericalExistenceStatements
import Langlands.Shimura.Unitary.KottwitzTestDatumInputStatements
import Langlands.Shimura.Unitary.KottwitzSatakeInputStatements
import Langlands.Shimura.Unitary.KottwitzGeometricDescent

/-! # Reduction of the existence of Kottwitz's spherical base change to its local inputs

`sphericalBaseChangeExistence_of_inputs` derives `SphericalBaseChangeExistenceStatement`
(module `KottwitzSphericalExistenceStatements`) from the five propositions of the modules
`KottwitzTestDatumInputStatements` (geometric chart, Frobenius extension, topology of the
levels) and `KottwitzSatakeInputStatements` (Iwasawa exponents, Satake isomorphism). The
module proves the remaining parts itself:

* the Hodge representative (`exists_hodgeRepresentative`): over an unramified extension of
  degree a multiple of the local degree, the point with matrices `diag(p, …, p, 1, …, 1)` and
  multiplier `p` is a similitude point;
* the base-change homomorphism (`nonempty_sphericalBaseChange`): the norm pushforward of the
  Satake transform over the extension lands in the Satake image over `ℚ_p`
  (`mapDomain_normCochar_mem`, because the norm of cocharacters commutes with the relative Weyl
  group and preserves `⟨2ρ, ·⟩` up to the factor `r`), and injectivity of the base Satake
  transform turns the resulting map into a `ℚ`-algebra homomorphism
  (`exists_algHom_of_satake`).

See `KottwitzSphericalBaseChangeReduction.md`.
-/

noncomputable section

open NumberField
open scoped TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

/-! ### The half-sum of positive roots and the Galois action on cocharacters -/

section Cocharacters

variable {E : Type u} [Field E] [NumberField E] {n : ℕ}

private theorem rho_coeff_rev (k : Fin n) :
    ((n : ℤ) - 1 - 2 * ((Fin.rev k : ℕ) : ℤ)) = -((n : ℤ) - 1 - 2 * (k : ℤ)) := by
  have hk := k.isLt
  rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  ring

private theorem sum_rho_coeff_mul_rev (f : Fin n → ℤ) :
    ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * f (Fin.rev k) =
      -∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * f k := by
  rw [← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun k => ?_)
  simp only [Fin.revPerm_apply, rho_coeff_rev]
  ring

private theorem sum_rho_coeff : ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) = 0 := by
  have h := sum_rho_coeff_mul_rev (n := n) (fun _ => 1)
  simp only [mul_one] at h
  linarith

theorem twoRhoPairing_add (a b : Cocharacter E n) :
    twoRhoPairing (a + b) = twoRhoPairing a + twoRhoPairing b := by
  simp only [twoRhoPairing, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem twoRhoPairing_zero : twoRhoPairing (0 : Cocharacter E n) = 0 := by
  simp [twoRhoPairing]

/-- The pairing with `2ρ` is invariant under every conjugation-compatible permutation. -/
theorem twoRhoPairing_cocharPullback (G : CMPerm (E →+* ℝ)) (a : Cocharacter E n) :
    twoRhoPairing (cocharPullback n G a) = twoRhoPairing a := by
  have hτ : ∀ τ, ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * (cocharPullback n G a).2 τ k =
      ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * a.2 (CMPerm.base G τ) k := by
    intro τ
    rw [cocharPullback_apply]
    by_cases h : CMPerm.crosses G τ = true
    · have hs := sum_rho_coeff (n := n)
      simp only [Finset.sum_sub_distrib] at hs
      simp only [h, ite_true, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        sum_rho_coeff_mul_rev (fun k => a.2 (CMPerm.base G τ) k)]
      rw [hs]
      ring
    · simp only [h, Bool.false_eq_true, ite_false]
  unfold twoRhoPairing
  rw [Finset.sum_congr rfl (fun τ _ => hτ τ)]
  exact Equiv.sum_comp (CMPerm.base G)
    (fun τ => ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * a.2 τ k)

theorem twoRhoPairing_normCochar (G : CMPerm (E →+* ℝ)) (r : ℕ) (a : Cocharacter E n) :
    twoRhoPairing (normCochar n G r a) = r * twoRhoPairing a := by
  induction r with
  | zero => simp [normCochar, twoRhoPairing_zero]
  | succ r ih =>
    simp only [normCochar] at ih ⊢
    rw [Finset.sum_range_succ, twoRhoPairing_add, ih, twoRhoPairing_cocharPullback]
    push_cast
    ring

/-- The norm of a cocharacter fixed by `G ^ r` is fixed by `G`. -/
theorem cocharPullback_normCochar (G : CMPerm (E →+* ℝ)) (r : ℕ) (a : Cocharacter E n)
    (ha : cocharPullback n (G ^ r) a = a) :
    cocharPullback n G (normCochar n G r a) = normCochar n G r a := by
  simp only [normCochar, map_sum]
  have h : ∀ i : ℕ, cocharPullback n G (cocharPullback n (G ^ i) a) =
      cocharPullback n (G ^ (i + 1)) a := by
    intro i
    rw [pow_succ, cocharPullback_mul]
  simp only [h]
  have h0 : cocharPullback n (G ^ 0) a = a := by
    rw [pow_zero]
    exact cocharPullback_one a
  have hs := Finset.sum_range_succ' (fun i => cocharPullback n (G ^ i) a) r
  rw [Finset.sum_range_succ, ha, h0] at hs
  exact (add_right_cancel hs).symm

/-- The norm of cocharacters as an additive map. -/
def normCocharHom (G : CMPerm (E →+* ℝ)) (r : ℕ) : Cocharacter E n →+ Cocharacter E n :=
  ∑ i ∈ Finset.range r, cocharPullback n (G ^ i)

theorem coe_normCocharHom (G : CMPerm (E →+* ℝ)) (r : ℕ) :
    ⇑(normCocharHom (n := n) G r) = normCochar n G r := by
  funext a
  simp [normCocharHom, normCochar]

/-! ### Weyl elements -/

/-- The action of a Weyl element as an additive map. -/
def weylHom (w : (E →+* ℝ) → Equiv.Perm (Fin n)) : Cocharacter E n →+ Cocharacter E n where
  toFun := weylAct w
  map_zero' := rfl
  map_add' _ _ := rfl

theorem weylAct_inv (w : (E →+* ℝ) → Equiv.Perm (Fin n)) (a : Cocharacter E n) :
    weylAct (fun τ => (w τ)⁻¹) (weylAct w a) = a := by
  simp [weylAct, Equiv.Perm.inv_def]

theorem weylAct_inv' (w : (E →+* ℝ) → Equiv.Perm (Fin n)) (a : Cocharacter E n) :
    weylAct w (weylAct (fun τ => (w τ)⁻¹) a) = a := by
  simp [weylAct, Equiv.Perm.inv_def]

theorem weylAct_injective (w : (E →+* ℝ) → Equiv.Perm (Fin n)) :
    Function.Injective (weylAct w) :=
  Function.LeftInverse.injective (weylAct_inv w)

theorem weylAct_surjective (w : (E →+* ℝ) → Equiv.Perm (Fin n)) :
    Function.Surjective (weylAct w) :=
  Function.RightInverse.surjective (weylAct_inv' w)

theorem IsGaloisFixedWeylElement.pow {G : CMPerm (E →+* ℝ)}
    {w : (E →+* ℝ) → Equiv.Perm (Fin n)} (h : IsGaloisFixedWeylElement G w) (r : ℕ) :
    IsGaloisFixedWeylElement (G ^ r) w := by
  intro a
  rw [cocharPullback_pow, cocharPullback_pow]
  exact Function.Commute.iterate_right (f := weylAct w) (g := cocharPullback n G) h r a

theorem weylAct_normCochar {G : CMPerm (E →+* ℝ)} {w : (E →+* ℝ) → Equiv.Perm (Fin n)}
    (h : IsGaloisFixedWeylElement G w) (r : ℕ) (a : Cocharacter E n) :
    weylAct w (normCochar n G r a) = normCochar n G r (weylAct w a) := by
  simp only [normCochar]
  change weylHom w _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => h.pow i a

/-- The norm pushforward carries the rational Satake image of degree `r` into that of
degree one. -/
theorem mapDomain_normCochar_mem {G : CMPerm (E →+* ℝ)} {p r : ℕ}
    {ψ : Cocharacter E n →₀ ℂ} (hψ : ψ ∈ rationalSatakeImage G p r) :
    Finsupp.mapDomain (normCochar n G r) ψ ∈ rationalSatakeImage G p 1 := by
  obtain ⟨hsupp, hweyl, hrat⟩ := hψ
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
    rw [pow_one]
    exact cocharPullback_normCochar G r a (hsupp a ha)
  · intro w hw b
    rw [pow_one] at hw
    have hwr := hw.pow r
    have hinj : Function.Injective (weylAct w) := weylAct_injective w
    have hinv : Finsupp.mapDomain (weylAct w) ψ = ψ := by
      ext c
      obtain ⟨d, rfl⟩ := weylAct_surjective w c
      rw [Finsupp.mapDomain_apply_of_injective hinj, hweyl w hwr d]
    have hcomm : Finsupp.mapDomain (weylAct w) (Finsupp.mapDomain (normCochar n G r) ψ) =
        Finsupp.mapDomain (normCochar n G r) ψ := by
      rw [← Finsupp.mapDomain_comp,
        show weylAct w ∘ normCochar n G r = normCochar n G r ∘ weylAct w from
          funext fun a => weylAct_normCochar hw r a,
        Finsupp.mapDomain_comp, hinv]
    calc Finsupp.mapDomain (normCochar n G r) ψ (weylAct w b)
        = Finsupp.mapDomain (weylAct w) (Finsupp.mapDomain (normCochar n G r) ψ)
            (weylAct w b) := by rw [hcomm]
      _ = _ := Finsupp.mapDomain_apply_of_injective hinj _ b
  · intro b
    choose q hq using hrat
    refine ⟨∑ a ∈ ψ.support, if normCochar n G r a = b then q a else 0, ?_⟩
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Rat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.single_apply]
    split_ifs with h
    · rw [hq a, ← h, twoRhoPairing_normCochar]
      congr 2
      push_cast
      ring
    · simp

end Cocharacters

/-! ### An algebra map from compatible Satake transforms -/

theorem exists_algHom_of_satake {H₁ H₂ : Type*} [Ring H₁] [Algebra ℚ H₁] [Ring H₂]
    [Algebra ℚ H₂] {X : Type*} [AddCommMonoid X]
    (S₁ : H₁ → (X →₀ ℂ)) (S₂ : H₂ → (X →₀ ℂ)) (N : X →+ X)
    (h₁add : ∀ f g, S₁ (f + g) = S₁ f + S₁ g)
    (h₁smul : ∀ (c : ℚ) f, S₁ (c • f) = (c : ℂ) • S₁ f)
    (h₁one : S₁ 1 = Finsupp.single 0 1)
    (h₁mul : ∀ f g, AddMonoidAlgebra.ofCoeff (S₁ (f * g)) =
      AddMonoidAlgebra.ofCoeff (S₁ f) * AddMonoidAlgebra.ofCoeff (S₁ g))
    (h₂add : ∀ f g, S₂ (f + g) = S₂ f + S₂ g)
    (h₂smul : ∀ (c : ℚ) f, S₂ (c • f) = (c : ℂ) • S₂ f)
    (h₂one : S₂ 1 = Finsupp.single 0 1)
    (h₂mul : ∀ f g, AddMonoidAlgebra.ofCoeff (S₂ (f * g)) =
      AddMonoidAlgebra.ofCoeff (S₂ f) * AddMonoidAlgebra.ofCoeff (S₂ g))
    (h₂inj : Function.Injective S₂)
    (hrange : ∀ f, Finsupp.mapDomain N (S₁ f) ∈ Set.range S₂) :
    ∃ φ : H₁ →ₐ[ℚ] H₂, ∀ f, S₂ (φ f) = Finsupp.mapDomain N (S₁ f) := by
  choose φ hφ using hrange
  have hzero₁ : S₁ 0 = 0 := by
    have h := h₁add 0 0
    rw [add_zero] at h
    simpa using h
  have hzero₂ : S₂ 0 = 0 := by
    have h := h₂add 0 0
    rw [add_zero] at h
    simpa using h
  have key : ∀ x : X →₀ ℂ, AddMonoidAlgebra.ofCoeff (Finsupp.mapDomain N x) =
      AddMonoidAlgebra.mapDomain N (AddMonoidAlgebra.ofCoeff x) := fun _ => rfl
  refine ⟨
    { toFun := φ
      map_one' := ?_
      map_mul' := ?_
      map_zero' := ?_
      map_add' := ?_
      commutes' := ?_ }, fun f => hφ f⟩
  · apply h₂inj
    rw [hφ, h₁one, Finsupp.mapDomain_single, map_zero, h₂one]
  · intro f g
    apply h₂inj
    apply AddMonoidAlgebra.ofCoeff_injective
    rw [hφ, h₂mul, hφ, hφ, key, key, key, h₁mul, AddMonoidAlgebra.mapDomain_mul]
  · apply h₂inj
    rw [hφ, hzero₁, Finsupp.mapDomain_zero, hzero₂]
  · intro f g
    apply h₂inj
    rw [hφ, h₂add, hφ, hφ, h₁add, Finsupp.mapDomain_add]
  · intro c
    apply h₂inj
    rw [hφ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, h₁smul,
      Finsupp.mapDomain_smul, h₁one, Finsupp.mapDomain_single, map_zero, h₂smul, h₂one]

/-! ### The Satake transform is `ℚ`-linear -/

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

section Linear

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type*} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

theorem satakeTransform_add (r : ℕ) {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents hΦ C e J) (f g : LevelHecke.LevelHeckeAlgebra ℚ J) :
    satakeTransform hΦ C e r I (f + g) =
      satakeTransform hΦ C e r I f + satakeTransform hΦ C e r I g := by
  unfold satakeTransform
  change (f.1 + g.1).sum _ = _
  rw [Finsupp.sum_add_index']
  · intro q
    simp
  · intro q z₁ z₂
    push_cast
    rw [add_mul, Finsupp.single_add]

theorem satakeTransform_smul (r : ℕ) {J : Subgroup (σ.rationalInvolution.Points S)}
    (I : IwasawaExponents hΦ C e J) (k : ℚ) (f : LevelHecke.LevelHeckeAlgebra ℚ J) :
    satakeTransform hΦ C e r I (k • f) = (k : ℂ) • satakeTransform hΦ C e r I f := by
  unfold satakeTransform
  change (k • f.1).sum _ = _
  rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
  · refine Finsupp.sum_congr fun q _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul]
    push_cast
    ring_nf
  · intro q
    simp

end Linear

/-! ### The Hodge representative -/

section Hodge

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

/-- A signature function is invariant under every multiple of the local degree of the
Frobenius permutation. -/
theorem nfun_frobeniusPerm_pow_localDegree_mul (nfun : (K →+* ℂ) → ℕ) (j : ℕ)
    (i : K →+* ℂ) :
    nfun ((frobeniusPerm K p θ ^ (localDegree p θ nfun * j)) i) = nfun i := by
  rw [pow_mul]
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih]
    exact hodgeOrbitDegree_preserves (frobeniusPerm K p θ) nfun i

/-- Over an unramified extension of degree a multiple of the local degree, the Hodge
cocharacter evaluated at `p` is represented by a point of the similitude group: the point
with diagonal matrices `diag(p, …, p, 1, …, 1)` (with `nfun i` entries `p`) and multiplier
`p`. This version assumes the scalar tower `E → K → A`; `exists_hodgeRepresentative` removes
that assumption. -/
theorem exists_hodgeRepresentative_of_isScalarTower [IsScalarTower E K A] [Module.Finite ℚ A]
    (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) (C : GeometricChart c θ)
    {nfun : (K →+* ℂ) → ℕ} (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {j : ℕ} (X : FrobeniusExtension.{uU} p (localDegree p θ nfun * j)) :
    ∃ g : σ.rationalInvolution.Points X.field.Carrier,
      IsHodgeRepresentative C (X.embedding.restrictScalars ℚ) nfun g := by
  classical
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let d : (K →+* ℂ) → Fin n → PadicAlgCl p := fun i k =>
    (p : PadicAlgCl p) ^ (if k.val < nfun i then 1 else 0 : ℕ)
  let M : (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p) := fun i => Matrix.diagonal (d i)
  let N : (K →+* ℂ) → Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
    fun i => Matrix.diagonal fun k => (d i k)⁻¹
  have hdrange : ∀ i k, d i k ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)) := fun i k =>
    ⟨(p : ℚ_[p]) ^ (if k.val < nfun i then 1 else 0 : ℕ), by
      simp only [d]
      split_ifs <;> simp⟩
  have hdiag : ∀ f : Fin n → PadicAlgCl p,
      (∀ k, f k ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p))) →
      ∀ a b, Matrix.diagonal f a b ∈ Set.range (algebraMap ℚ_[p] (PadicAlgCl p)) := by
    intro f hf a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.diagonal_apply_eq]
      exact hf a
    · rw [Matrix.diagonal_apply_ne _ hab]
      exact ⟨0, map_zero _⟩
  have hfrob : ∀ i, d ((frobeniusPerm K p θ ^ (localDegree p θ nfun * j)) i) = d i := by
    intro i
    funext k
    simp only [d, nfun_frobeniusPerm_pow_localDegree_mul nfun j i]
  obtain ⟨x, hx⟩ := GeometricChart.exists_coordinatesOver_eq C hn hunr X M
    (fun i => hdiag _ (hdrange i)) (fun i => by simp only [M, hfrob])
  obtain ⟨y, hy⟩ := GeometricChart.exists_coordinatesOver_eq C hn hunr X N
    (fun i => hdiag _ fun k => by
      obtain ⟨q, hq⟩ := hdrange i k
      exact ⟨q⁻¹, by rw [map_inv₀, hq]⟩)
    (fun i => by simp only [N, hfrob])
  have hd0 : ∀ i k, d i k ≠ 0 := fun i k => pow_ne_zero _ hp
  have hxy : x * y = 1 := C.coordinatesOver_injective (X.embedding.restrictScalars ℚ) (by
    rw [map_mul, hx, hy, map_one]
    funext i
    change Matrix.diagonal (d i) * Matrix.diagonal (fun k => (d i k)⁻¹) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact mul_inv_cancel₀ (hd0 i k))
  have hyx : y * x = 1 := C.coordinatesOver_injective (X.embedding.restrictScalars ℚ) (by
    rw [map_mul, hx, hy, map_one]
    funext i
    change Matrix.diagonal (fun k => (d i k)⁻¹) * Matrix.diagonal (d i) = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext k
    exact inv_mul_cancel₀ (hd0 i k))
  have hstar : σ.rationalInvolution.baseChange X.field.Carrier x =
      algebraMap X.field.Carrier (X.field.Carrier ⊗[ℚ] A) (p : X.field.Carrier) * y :=
    C.coordinatesOver_injective (X.embedding.restrictScalars ℚ) (by
      funext i
      ext k l
      rw [C.coordinatesOver_involution _ hn, hx, map_mul, Pi.mul_apply,
        C.coordinatesOver_scalar, hy, map_natCast, Matrix.diagonal_mul]
      simp only [M, N, Matrix.diagonal_apply, Fin.rev_inj]
      by_cases hkl : l = k
      · subst hkl
        simp only [ite_true]
        have hk := l.isLt
        have hc := hconj i
        by_cases h : l.val < nfun i
        · have h' : ¬ (l.rev.val < nfun (ComplexEmbedding.conjugate i)) := by
            rw [Fin.val_rev]
            omega
          simp only [d, h, h', ite_true, ite_false, pow_zero, pow_one]
          exact (mul_inv_cancel₀ hp).symm
        · have h' : l.rev.val < nfun (ComplexEmbedding.conjugate i) := by
            rw [Fin.val_rev]
            omega
          simp only [d, h, h', ite_true, ite_false, pow_zero, pow_one, inv_one, mul_one]
      · simp only [hkl, Ne.symm hkl, ite_false, mul_zero])
  have hpS : (p : X.field.Carrier) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let g : σ.rationalInvolution.Points X.field.Carrier :=
    ⟨(⟨x, y, hxy, hyx⟩, Units.mk0 _ hpS), by
      rw [(σ.rationalInvolution.baseChange X.field.Carrier).mem_similitudes_iff]
      change x * σ.rationalInvolution.baseChange X.field.Carrier x =
        algebraMap X.field.Carrier _ (p : X.field.Carrier)
      rw [hstar, ← mul_assoc, ← Algebra.commutes, mul_assoc, hxy, mul_one]⟩
  refine ⟨g, ?_, fun i => ?_⟩
  · change (X.embedding.restrictScalars ℚ) (p : X.field.Carrier) = _
    exact map_natCast _ p
  · exact congrFun hx i

/-- The Hodge representative of `exists_hodgeRepresentative_of_isScalarTower` exists without
the scalar tower `E → K → A`. Replacing the `E`-algebra structure of `A` by the one through `K`
changes neither the underlying map of the involution nor the chart, the coordinates and the
similitude group, so the point obtained for the replaced structure is a Hodge representative
for the original one. -/
theorem exists_hodgeRepresentative [Module.Finite ℚ A] (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) (C : GeometricChart c θ)
    {nfun : (K →+* ℂ) → ℕ} (hconj : ∀ i, nfun i + nfun (ComplexEmbedding.conjugate i) = n)
    {j : ℕ} (X : FrobeniusExtension.{uU} p (localDegree p θ nfun * j)) :
    ∃ g : σ.rationalInvolution.Points X.field.Carrier,
      IsHodgeRepresentative C (X.embedding.restrictScalars ℚ) nfun g := by
  obtain ⟨charts, conj, conjInteger, involutionEq⟩ := c
  obtain ⟨placeEmbedding, restricts, integers, coordinates, extendsChart⟩ := C
  let originalAlgebra : Algebra E A := inferInstance
  let originalTower : IsScalarTower ℚ E A := inferInstance
  let τ := σ.involution.linear.toAddHom
  have hOne : τ 1 = 1 := σ.involution.map_one
  have hMul (x y : A) : τ (x * y) = τ y * τ x := σ.involution.map_mul x y
  have hInvolutive : Function.Involutive τ := σ.involution.involutive
  have hCenter (x : K) : τ (algebraMap K A x) = algebraMap K A (cmConjugation E K x) :=
    σ.onCenter x
  let : Algebra E A := Algebra.compHom A (algebraMap E K)
  let : IsScalarTower E K A := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower ℚ E A := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  -- The same involution, now linear for the `E`-algebra structure through `K`.
  let σ' : SecondKindInvolution E K A :=
    { involution :=
        { linear :=
            { toFun := τ
              map_add' := τ.map_add
              map_smul' := fun r x => by
                change τ (r • x) = r • τ x
                rw [Algebra.smul_def, Algebra.smul_def, hMul]
                change τ x * τ (algebraMap K A (algebraMap E K r)) =
                  algebraMap K A (algebraMap E K r) * τ x
                rw [hCenter, (cmConjugation E K).commutes]
                exact (Algebra.commutes _ _).symm }
          map_one := hOne
          map_mul := hMul
          involutive := hInvolutive }
      onCenter := hCenter }
  let c' : UnramifiedChart σ' (rationalPrimePlace p) n :=
    ⟨charts, conj, conjInteger, involutionEq⟩
  let C' : GeometricChart c' θ :=
    ⟨placeEmbedding, restricts, integers, coordinates, extendsChart⟩
  obtain ⟨g, hg⟩ := exists_hodgeRepresentative_of_isScalarTower hn hunr C' hconj X
  let : Algebra E A := originalAlgebra
  let : IsScalarTower ℚ E A := originalTower
  exact ⟨g, hg⟩

end Hodge

/-! ### Spherical base change from the Satake isomorphisms -/

section BaseChange

variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable [Module.Finite ℚ A] {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

private local instance (X : PadicField.{uU} p) : CharZero X.Carrier :=
  Algebra.charZero_of_charZero (Padic p) X.Carrier

/-- Satake isomorphisms at both levels give a spherical base change: the norm pushforward of
the Satake transform of an element of the extension's Hecke algebra lies in the Satake image
at the base level, and its unique preimage defines an algebra homomorphism. -/
theorem nonempty_sphericalBaseChange (D : TestDatum.{u, v, w, uU} c θ nfun j)
    (Ib : IwasawaExponents hΦ D.geometric (baseEmbedding p) c.level)
    (Ie : IwasawaExponents hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      D.extensionSubgroup)
    (hb : IsSatakeIsomorphism hΦ D.geometric (baseEmbedding p) 1 Ib)
    (he : IsSatakeIsomorphism hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      (localDegree p θ nfun * j) Ie) :
    Nonempty (SphericalBaseChange hΦ D) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_satake
    (satakeTransform hΦ D.geometric (D.extension.embedding.restrictScalars ℚ)
      (localDegree p θ nfun * j) Ie)
    (satakeTransform hΦ D.geometric (baseEmbedding p) 1 Ib)
    (normCocharHom (frobeniusCMPerm hΦ θ) (localDegree p θ nfun * j))
    (satakeTransform_add hΦ _ Ie) (satakeTransform_smul hΦ _ Ie) he.1 he.2.1
    (satakeTransform_add hΦ _ Ib) (satakeTransform_smul hΦ _ Ib) hb.1 hb.2.1 hb.2.2.1
    (fun f => by
      rw [coe_normCocharHom, hb.2.2.2]
      exact mapDomain_normCochar_mem (by rw [← he.2.2.2]; exact Set.mem_range_self f))
  exact ⟨⟨Ib, Ie, φ, fun f => by rw [hφ, coe_normCocharHom]⟩⟩

end BaseChange

/-! ### Assembly -/

variable (σ : SecondKindInvolution E K A) (n : ℕ)

/-- Kottwitz's local test datum and spherical base change exist for charts of positive rank
`n` (the proposition assumes `0 < n`) once the geometric chart, the Frobenius extensions, the
topology of the levels, the Iwasawa exponents and the Satake isomorphisms are available. -/
theorem sphericalBaseChangeExistence_of_inputs
    (hC : GeometricChartExistenceStatement.{u, v, w} σ n)
    (hX : FrobeniusExtensionExistenceStatement.{uU})
    (hT : ChartLevelTopologyStatement.{u, v, w, uU} σ n)
    (hI : IwasawaExponentsExistenceStatement.{u, v, w, uU} σ n hΦ)
    (hS : SatakeIsomorphismStatement.{u, v, w, uU} σ n hΦ) :
    SphericalBaseChangeExistenceStatement.{u, v, w, uU} σ n hΦ := by
  intro hn p _ hunr c θ nfun hconj j hj
  obtain ⟨C⟩ := hC p c θ
  -- The coordinates of `C` identify `ℚ̄_p ⊗_ℚ A` with a finite product of matrix algebras,
  -- so `A` is finite-dimensional over `ℚ` by faithfully flat descent.
  have : Module.Finite ℚ A := by
    let : Fintype (K →+* ℂ) := Fintype.ofFinite _
    have : Module.Finite (PadicAlgCl p) (PadicAlgCl p ⊗[ℚ] A) :=
      Module.Finite.of_surjective C.coordinates.symm.toLinearEquiv.toLinearMap
        C.coordinates.symm.surjective
    exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat (PadicAlgCl p)
  obtain ⟨X⟩ := hX p (localDegree p θ nfun * j)
    (Nat.mul_pos (hodgeOrbitDegree_pos _ _) hj)
  obtain ⟨⟨hbo, hbc⟩, hext⟩ := hT hn p hunr c θ C
  obtain ⟨g, hg⟩ := exists_hodgeRepresentative hn hunr C hconj X
  let D : TestDatum.{u, v, w, uU} c θ nfun j :=
    { cmUnramified := hunr
      hodgeConjugate := hconj
      geometric := C
      extension := X
      baseOpen := hbo
      baseCompact := hbc
      extensionOpen := (hext _ X).1
      extensionCompact := (hext _ X).2
      representative := g
      representative_spec := hg }
  obtain ⟨⟨Ib⟩, hIe⟩ := hI hn p hunr c θ C
  obtain ⟨Ie⟩ := hIe _ X
  obtain ⟨hSb, hSe⟩ := hS hn p hunr c θ C
  exact ⟨D, nonempty_sphericalBaseChange hΦ D Ib Ie (hSb Ib) (hSe _ X Ie)⟩

end Langlands.Shimura.KottwitzLocal
