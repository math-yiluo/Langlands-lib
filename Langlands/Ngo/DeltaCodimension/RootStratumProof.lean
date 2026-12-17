import Langlands.Ngo.DeltaCodimension.RootStratum
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Roots

/-! # The root valuation stratum as an image of twisted Cartan arcs

The quotient stratum `rootStratum F w ζ m` is the image of the twisted source arcs
under evaluation of any twist `g` of the basic invariants, and each exact fibre of
this evaluation is finite. The image equality uses the parametrization of twisted
arcs by `TwistedBasis.expand` and the compatibility of evaluation with expansion.
The finiteness uses the Weyl orbit polynomial of each coordinate function. -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RootValuation

open Module AffineJet

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {w : V ≃ₗ[k] V} {ζ : k} {ℓ n : ℕ}

/-- Substituting `u ^ ℓ` for the parameter loses no coefficient. -/
theorem powerSeries_expand_injective (hℓ : ℓ ≠ 0) :
    Function.Injective (PowerSeries.expand (R := k) ℓ hℓ) := by
  intro p q h
  ext r
  simpa only [PowerSeries.coeff_expand_mul] using congrArg (PowerSeries.coeff (ℓ * r)) h

/-- A shifted expansion selects a single residue class of exponents. -/
theorem coeff_X_pow_mul_expand (hℓ : 0 < ℓ) (s : Fin ℓ) (p : PowerSeries k) (r : ℕ) :
    PowerSeries.coeff r (PowerSeries.X ^ s.val * PowerSeries.expand ℓ hℓ.ne' p) =
      if s.val = r % ℓ then PowerSeries.coeff (r / ℓ) p else 0 := by
  by_cases hs : s.val = r % ℓ
  · rw [ite_eq_left hs]
    conv_lhs => rw [← Nat.mod_add_div r ℓ, ← hs, Nat.add_comm]
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_expand_mul]
  · rw [ite_eq_right hs, PowerSeries.coeff_X_pow_mul']
    split
    · apply PowerSeries.coeff_expand_of_not_dvd
      rintro ⟨m, hm⟩
      have hr : r = s.val + ℓ * m := by omega
      apply hs
      rw [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt s.isLt]
    · rfl

namespace TwistedBasis

variable (E : TwistedBasis w ζ ℓ n) (B : Basis (Fin n) k V)

/-- Row `j` of the twisted substitution, evaluated at the expanded base series,
is coordinate `j` of the expanded vector series. -/
theorem eval_matrix_form (x : Fin n → PowerSeries k) (j : Fin n) :
    MvPolynomial.eval ((PowerSeries.expand ℓ E.period_pos.ne').toRingHom ∘ x)
        (∑ a, MvPolynomial.C (E.matrix B j a) * MvPolynomial.X a) =
      seriesCoordinates B (E.expand x) j := by
  ext r
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Function.comp_apply,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, TwistedBasis.matrix, Matrix.of_apply,
    mul_assoc, PowerSeries.coeff_C_mul, seriesCoordinates,
    PowerSeries.coeff_mk, TwistedBasis.expand, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [coeff_X_pow_mul_expand E.period_pos (E.shift a)]
  split <;> simp [mul_comm]

/-- For any twist `g` of `f`, evaluation of `g` followed by expansion is
evaluation of `f` at the ordinary coordinates of the expanded series. No
invariance of `f` is needed. -/
theorem expand_evalArc {f : Fin n → MvPolynomial (Fin n) k}
    {g : Fin n → MvPolynomial (Fin n) (PowerSeries k)} (hg : E.IsTwist B f g)
    (x : Fin n → PowerSeries k) (i : Fin n) :
    PowerSeries.expand ℓ E.period_pos.ne' (evalArc g x i) =
      MvPolynomial.eval₂ PowerSeries.C (seriesCoordinates B (E.expand x)) (f i) := by
  change (PowerSeries.expand ℓ E.period_pos.ne').toRingHom (MvPolynomial.eval x (g i)) = _
  rw [MvPolynomial.map_eval, hg i, MvPolynomial.eval_eval₂]
  refine MvPolynomial.eval₂Hom_congr ?_ ?_ rfl
  · ext c
    simp
  · funext j
    exact E.eval_matrix_form B x j

end TwistedBasis

end Langlands.RootValuation

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet
open scoped TensorProduct

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]

/-- `toralArc` on a linear function. -/
theorem toralArc_ι (y : ℕ → Local.toralLie k X) (z : k ⊗[ℤ] X) :
    toralArc y (SymmetricAlgebra.ι k _ z) = PowerSeries.mk fun j => y j z := by
  simp [toralArc, SymmetricAlgebra.lift_ι_apply]

/-- In the coordinates of a lattice basis, `toralArc y` evaluates a polynomial
at the coordinate series of `y` in the dual basis. -/
theorem toralArc_eq_eval₂ {n : ℕ} (B : Basis (Fin n) ℤ X) (y : ℕ → Local.toralLie k X)
    (q : toralAlgebra k X) :
    toralArc y q = MvPolynomial.eval₂ PowerSeries.C (seriesCoordinates (cartanBasis k B) y)
      (toralCoordinates k B q) := by
  have h : toralArc y = (MvPolynomial.aeval (seriesCoordinates (cartanBasis k B) y)).comp
      (toralCoordinates k B).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply (B.baseChange k).ext
    intro i
    have hi : toralCoordinates k B (SymmetricAlgebra.ι k (k ⊗[ℤ] X) (1 ⊗ₜ[ℤ] B i)) =
        MvPolynomial.X i :=
      toralCoordinates_linear k B i
    show toralArc y (SymmetricAlgebra.ι k _ (B.baseChange k i)) =
      MvPolynomial.aeval (seriesCoordinates (cartanBasis k B) y)
        (toralCoordinates k B (SymmetricAlgebra.ι k _ (B.baseChange k i)))
    rw [Basis.baseChange_apply, hi, MvPolynomial.aeval_X, toralArc_ι]
    ext j
    simp [seriesCoordinates, cartanBasis]
  rw [h]
  rfl

section Orbit

variable {P : RootDatum ι X Y}

/-- The product of the factors `T - σ z` over the Weyl group, for a function `z`
on the split Cartan. -/
def orbitPolynomial [Fintype P.weylGroup] (z : toralAlgebra k X) : Polynomial (toralAlgebra k X) :=
  ∏ σ : P.weylGroup, (Polynomial.X - Polynomial.C (toralAction k P σ z))

/-- The orbit polynomial is monic. -/
theorem orbitPolynomial_monic [Fintype P.weylGroup] (z : toralAlgebra k X) :
    (orbitPolynomial (P := P) z).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

/-- The orbit polynomial of `z` vanishes at `z`, from the factor of the identity. -/
theorem eval_orbitPolynomial [Fintype P.weylGroup] (z : toralAlgebra k X) :
    (orbitPolynomial (P := P) z).eval z = 0 := by
  rw [orbitPolynomial, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simp)

/-- The Weyl group permutes the factors, so every coefficient is invariant. -/
theorem coeff_orbitPolynomial_mem [Fintype P.weylGroup] (z : toralAlgebra k X) (j : ℕ) :
    (orbitPolynomial (P := P) z).coeff j ∈ toralInvariants k P := by
  intro τ
  change toralAction k P τ _ = _
  have h : (orbitPolynomial (P := P) z).map (toralAction k P τ).toRingHom =
      orbitPolynomial (P := P) z := by
    simp only [orbitPolynomial, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ ?_
    intro σ
    simp [map_mul]
  calc toralAction k P τ ((orbitPolynomial (P := P) z).coeff j)
      = ((orbitPolynomial (P := P) z).map (toralAction k P τ).toRingHom).coeff j :=
        (Polynomial.coeff_map _ _).symm
    _ = (orbitPolynomial (P := P) z).coeff j := by rw [h]

/-- The orbit polynomial comes from a polynomial over the invariants. -/
theorem orbitPolynomial_mem_lifts [Fintype P.weylGroup] (z : toralAlgebra k X) :
    orbitPolynomial (P := P) z ∈ Polynomial.lifts (toralInvariants k P).val.toRingHom :=
  (Polynomial.lifts_iff_coeff_lifts _).mpr fun j => ⟨⟨_, coeff_orbitPolynomial_mem z j⟩, rfl⟩

end Orbit

variable [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y}

/-- On the image of the twisted polynomial map, the invariant values after
substitution of `u ^ ℓ` are those of the expanded Cartan arc. -/
theorem expand_invariantArc_evalArc (F : ToralGenerators k P) {w : P.weylGroup} {ζ : k} {ℓ : ℕ}
    (B : Basis (Fin (finrank ℤ X)) ℤ X)
    (E : TwistedBasis (Local.lieAction k P w) ζ ℓ (finrank ℤ X))
    {g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k)}
    (hg : E.IsTwist (cartanBasis k B) (F.polynomial B) g)
    (x : Fin (finrank ℤ X) → PowerSeries k) (p : toralInvariants k P) :
    PowerSeries.expand ℓ E.period_pos.ne' (invariantArc F (evalArc g x) p) =
      toralArc (E.expand x) p.val := by
  have h : ((PowerSeries.expand ℓ E.period_pos.ne').comp (invariantArc F (evalArc g x))).comp
      F.equiv.toAlgHom =
      ((toralArc (E.expand x)).comp (toralInvariants k P).val).comp F.equiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, Subalgebra.coe_val]
    rw [toralArc_eq_eval₂ B]
    change _ = MvPolynomial.eval₂ PowerSeries.C _ (F.polynomial B i)
    rw [← E.expand_evalArc (cartanBasis k B) hg x i]
    simp [invariantArc, evalArc]
  have h' := congrArg (fun φ => φ (F.equiv.symm p)) h
  simpa using h'

/-- Evaluating the generator `i` of the invariants gives the coordinate `i`. -/
theorem invariantArc_equiv_X (F : ToralGenerators k P)
    (a : Fin (finrank ℤ X) → PowerSeries k) (i : Fin (finrank ℤ X)) :
    invariantArc F a (F.equiv (MvPolynomial.X i)) = a i := by
  simp [invariantArc]

/-- The intrinsic root valuation stratum is the image of the twisted source arcs, and
the exact fibres of the evaluation map on them are finite. -/
theorem rootStratumImage : RootStratumImageStatement := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b _ F w ζ m B E g hg S
  refine ⟨?_, ?_⟩
  · ext a
    constructor
    · rintro ⟨y, hy, hp⟩
      obtain ⟨x, rfl⟩ : y ∈ Set.range E.expand := by
        rw [E.range_expand]
        exact hy.1
      refine ⟨x, hy, ?_⟩
      funext i
      apply powerSeries_expand_injective E.period_pos.ne'
      have h1 := hp (F.equiv (MvPolynomial.X i))
      have h2 := expand_invariantArc_evalArc F B E hg x (F.equiv (MvPolynomial.X i))
      rw [invariantArc_equiv_X] at h1 h2
      exact h2.trans h1.symm
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E.expand x, hx, expand_invariantArc_evalArc F B E hg x⟩
  · intro a
    classical
    let _ : Fintype P.weylGroup := Fintype.ofFinite _
    let z : Fin (finrank ℤ X) → toralAlgebra k X := fun i => toralLinear k (B i)
    have hlift (i : Fin (finrank ℤ X)) := orbitPolynomial_mem_lifts (P := P) (z i)
    choose Q hQ using fun i => Polynomial.mem_lifts _ |>.mp (hlift i)
    let c : toralInvariants k P →+* PowerSeries k :=
      ((PowerSeries.expand (orderOf w) E.period_pos.ne').comp (invariantArc F a)).toRingHom
    let R : Fin (finrank ℤ X) → Polynomial (PowerSeries k) := fun i => (Q i).map c
    let Θ : (Fin (finrank ℤ X) → PowerSeries k) → Fin (finrank ℤ X) → PowerSeries k :=
      fun x i => toralArc (E.expand x) (z i)
    have hΘ : Function.Injective Θ := by
      intro x x' h
      apply E.expand_injective
      funext j
      apply (B.baseChange k).ext
      intro i
      have := congrArg (PowerSeries.coeff j) (congrFun h i)
      simpa [Θ, z, toralLinear, toralArc_ι] using this
    have hfin : (Set.pi Set.univ fun i => ((R i).roots.toFinset : Set (PowerSeries k))).Finite :=
      Set.Finite.pi fun i => Finset.finite_toSet _
    refine (hfin.preimage hΘ.injOn).subset ?_
    rintro x ⟨-, hxa⟩
    intro i _
    have hc : (toralArc (E.expand x)).toRingHom.comp (toralInvariants k P).val.toRingHom = c := by
      refine RingHom.ext fun p => ?_
      change toralArc (E.expand x) p.val =
        PowerSeries.expand (orderOf w) E.period_pos.ne' (invariantArc F a p)
      rw [← hxa]
      exact (expand_invariantArc_evalArc F B E hg x p).symm
    have hR : R i = (orbitPolynomial (P := P) (z i)).map (toralArc (E.expand x)).toRingHom := by
      rw [← hQ i, Polynomial.map_map, hc]
    have hmonic : (R i).Monic := by
      rw [hR]
      exact (orbitPolynomial_monic _).map _
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    rw [Polynomial.mem_roots hmonic.ne_zero, Polynomial.IsRoot, hR, Polynomial.eval_map]
    change Polynomial.eval₂ (toralArc (E.expand x)).toRingHom
      ((toralArc (E.expand x)).toRingHom (z i)) (orbitPolynomial (z i)) = 0
    rw [Polynomial.eval₂_at_apply, eval_orbitPolynomial, map_zero]

end Langlands.Ngo.DeltaCodimension
