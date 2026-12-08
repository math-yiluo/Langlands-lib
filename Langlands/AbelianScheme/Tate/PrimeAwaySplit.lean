import Langlands.AbelianScheme.Tate.RestrictedProductComparison

/-! # Splitting the Tate module at one prime -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

universe u v

namespace Langlands.GroupScheme.Tate.PrimeComparison

open Langlands.TateTwist.Divisibility (AwayPrime)

attribute [local instance] primeFact

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)
    (p : ℕ) [Fact p.Prime]

private theorem eq_of_not_coprime (q : Nat.Primes) (h : ¬ Nat.Coprime (q : ℕ) p) :
    q = ⟨p, Fact.out⟩ := by
  have hd : (q : ℕ) ∣ p := by
    by_contra hnd
    exact h ((q.property.coprime_iff_not_dvd).mpr hnd)
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.property (Fact.out : p.Prime)).mp hd)

private def combineCoordinates {M : Nat.Primes → Type v}
    (x : M ⟨p, Fact.out⟩) (y : (q : AwayPrime p) → M q.val) (q : Nat.Primes) : M q :=
  if h : Nat.Coprime (q : ℕ) p then y ⟨q, h⟩ else (eq_of_not_coprime p q h).symm ▸ x

private theorem combineCoordinates_at_prime {M : Nat.Primes → Type v}
    (x : M ⟨p, Fact.out⟩) (y : (q : AwayPrime p) → M q.val) :
    combineCoordinates p x y ⟨p, Fact.out⟩ = x := by
  have hn : ¬ Nat.Coprime p p := fun h =>
    (Fact.out : p.Prime).coprime_iff_not_dvd.mp h dvd_rfl
  simp [combineCoordinates, hn]

private theorem combineCoordinates_away {M : Nat.Primes → Type v}
    (x : M ⟨p, Fact.out⟩) (y : (q : AwayPrime p) → M q.val) (q : AwayPrime p) :
    combineCoordinates p x y q.val = y q := by
  unfold combineCoordinates
  rw [dite_eq_left q.property]

/-- Split the full integral Tate module into its `p`-adic component and the
away-from-`p` Tate module. -/
def integralPrimeAwayEquiv : Full G T ≃+ PrimeAdic.Integral G T p × Away G T p := by
  let ef := (fullPrimeProductComparison G T).choose
  let ea := (awayPrimeProductComparison G T p).choose
  have hef := (fullPrimeProductComparison G T).choose_spec.1
  have hea := (awayPrimeProductComparison G T p).choose_spec.1
  have hf (x : Full G T) : ef x = toPrimeProduct G T x := DFunLike.congr_fun hef x
  have ha (x : Full G T) :
      ea (restrictAway G T p x) = primeProductRestrict G T p (ef x) := by
    rw [hf, ← toPrimeProduct_restrictAway]
    exact DFunLike.congr_fun hea _
  refine AddEquiv.ofBijective ((fullToPrime G T p).prod (restrictAway G T p)) ⟨?_, ?_⟩
  · intro x y h
    apply ef.injective
    funext q
    by_cases hq : Nat.Coprime (q : ℕ) p
    · have hxy : restrictAway G T p x = restrictAway G T p y := congrArg Prod.snd h
      exact congrFun ((ha x).symm.trans ((congrArg ea hxy).trans (ha y))) ⟨q, hq⟩
    · rw [eq_of_not_coprime p q hq, hf, hf]
      exact congrArg Prod.fst h
  · intro z
    let c : PrimeProduct G T := combineCoordinates p z.1 (ea z.2)
    refine ⟨ef.symm c, Prod.ext ?_ ?_⟩
    · change fullToPrime G T p (ef.symm c) = z.1
      have he := congrFun (hf (ef.symm c)) (⟨p, Fact.out⟩ : Nat.Primes)
      rw [ef.apply_symm_apply] at he
      exact he.symm.trans (combineCoordinates_at_prime p
        (M := fun q => PrimeAdic.Integral G T (q : ℕ)) z.1 (ea z.2))
    · apply ea.injective
      change ea (restrictAway G T p (ef.symm c)) = ea z.2
      rw [ha, ef.apply_symm_apply]
      funext q
      exact combineCoordinates_away p
        (M := fun q => PrimeAdic.Integral G T (q : ℕ)) z.1 (ea z.2) q

@[simp] theorem integralPrimeAwayEquiv_fst (x : Full G T) :
    (integralPrimeAwayEquiv G T p x).1 = fullToPrime G T p x := rfl

@[simp] theorem integralPrimeAwayEquiv_snd (x : Full G T) :
    (integralPrimeAwayEquiv G T p x).2 = restrictAway G T p x := rfl

private def combineRestricted (x : PrimeAdic.Rational G T p)
    (y : RationalAwayRestrictedProduct G T p) : RationalRestrictedProduct G T :=
  ⟨combineCoordinates p x y, by
    have hfin := Filter.eventually_cofinite.mp y.property
    refine Filter.eventually_cofinite.mpr
      (((hfin.image Subtype.val).union (Set.finite_singleton ⟨p, Fact.out⟩)).subset ?_)
    intro q hq
    by_cases hc : Nat.Coprime (q : ℕ) p
    · change combineCoordinates p (M := fun q => PrimeAdic.Rational G T (q : ℕ))
        x (fun r => y r) q ∉ PrimeAdic.integralImage G T q at hq
      let r : AwayPrime p := ⟨q, hc⟩
      have he : combineCoordinates p
          (M := fun q => PrimeAdic.Rational G T (q : ℕ)) x (fun s => y s) q = y r :=
        combineCoordinates_away p (M := fun q => PrimeAdic.Rational G T (q : ℕ))
          x (fun s => y s) r
      exact Or.inl ⟨r, fun h => hq (he.symm ▸ h), rfl⟩
    · exact Or.inr (eq_of_not_coprime p q hc)⟩

set_option maxHeartbeats 800000 in
/-- The full rational Tate module is the product of its rational `p`-adic
factor and the prime-to-`p` rational Tate module. -/
def rationalPrimeAwayEquiv :
    RationalFull G T ≃ₗ[ℚ] PrimeAdic.Rational G T p × RationalAway G T p := by
  let ef := rationalRestrictedProductEquiv G T
  let ea := rationalAwayRestrictedProductEquiv G T p
  have ha := rationalRestrictedProductEquiv_restrictAway G T p
  refine LinearEquiv.ofBijective ((rationalFullToPrime G T p).prod
    (rationalRestrictAway G T p)) ⟨?_, ?_⟩
  · intro x y h
    apply ef.injective
    ext q
    by_cases hq : Nat.Coprime (q : ℕ) p
    · have hxy : rationalRestrictAway G T p x = rationalRestrictAway G T p y :=
        congrArg Prod.snd h
      exact congrArg (fun w : RationalAwayRestrictedProduct G T p => w ⟨q, hq⟩)
        ((ha x).symm.trans ((congrArg ea hxy).trans (ha y)))
    · rw [eq_of_not_coprime p q hq]
      have hxy : rationalFullToPrime G T p x = rationalFullToPrime G T p y :=
        congrArg Prod.fst h
      let r : Nat.Primes := ⟨p, Fact.out⟩
      exact (rationalRestrictedProductEquiv_apply G T x r).trans
        (hxy.trans (rationalRestrictedProductEquiv_apply G T y r).symm)
  · intro z
    let c := combineRestricted G T p z.1 (ea z.2)
    refine ⟨ef.symm c, Prod.ext ?_ ?_⟩
    · change rationalFullToPrime G T p (ef.symm c) = z.1
      exact (rationalRestrictedProductEquiv_symm_apply G T c ⟨p, Fact.out⟩).trans
        (combineCoordinates_at_prime p
          (M := fun q => PrimeAdic.Rational G T (q : ℕ)) z.1 (fun r => ea z.2 r))
    · apply ea.injective
      change ea (rationalRestrictAway G T p (ef.symm c)) = ea z.2
      rw [ha]
      change restrictedProductRestrict G T p (ef (ef.symm c)) = ea z.2
      rw [ef.apply_symm_apply]
      ext q
      exact combineCoordinates_away p
        (M := fun q => PrimeAdic.Rational G T (q : ℕ)) z.1 (fun r => ea z.2 r) q

@[simp] theorem rationalPrimeAwayEquiv_fst (x : RationalFull G T) :
    (rationalPrimeAwayEquiv G T p x).1 = rationalFullToPrime G T p x := rfl

@[simp] theorem rationalPrimeAwayEquiv_snd (x : RationalFull G T) :
    (rationalPrimeAwayEquiv G T p x).2 = rationalRestrictAway G T p x := rfl

/-- The rational splitting carries an integral section to the rationalizations
of its two integral components. -/
theorem rationalPrimeAwayEquiv_toRational (x : Full G T) :
    rationalPrimeAwayEquiv G T p (toRational G T (fun _ => True) x) =
      (PrimeAdic.toRational G T p (fullToPrime G T p x),
        toRational G T (fun n => n.Coprime p) (restrictAway G T p x)) := by
  apply Prod.ext
  · exact rationalToPrime_toRational G T (fun _ => True) p (fun _ => trivial) x
  · exact rationalRestrictAway_tmul G T p 1 x

/-- The full integral lattice corresponds to the product of the integral
lattices in the two rational factors. -/
theorem rationalPrimeAwayEquiv_mem_integralImage (x : RationalFull G T) :
    x ∈ LinearMap.range (toRational G T (fun _ => True)) ↔
      (rationalPrimeAwayEquiv G T p x).1 ∈ PrimeAdic.integralImage G T p ∧
      (rationalPrimeAwayEquiv G T p x).2 ∈
        LinearMap.range (toRational G T (fun n => n.Coprime p)) := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [rationalPrimeAwayEquiv_toRational]
    exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let e := integralPrimeAwayEquiv G T p
    let z := e.symm (a, b)
    have hza : fullToPrime G T p z = a := congrArg Prod.fst (e.apply_symm_apply (a, b))
    have hzb : restrictAway G T p z = b := congrArg Prod.snd (e.apply_symm_apply (a, b))
    refine ⟨z, (rationalPrimeAwayEquiv G T p).injective ?_⟩
    rw [rationalPrimeAwayEquiv_toRational, hza, hzb]
    exact Prod.ext ha hb

/-- The scalar actions in the two rational factors are given by the prime
projection and away restriction of rationalized residue scalars. -/
theorem rationalPrimeAwayEquiv_scalarAction
    (a : ℚ ⊗[ℤ] Global.ProfiniteIntegerRing) (x : RationalFull G T) :
    rationalPrimeAwayEquiv G T p (rationalScalarAction G T (fun _ => True) a x) =
      (Global.ProfiniteIntegerRing.rationalToPadic p a • (rationalPrimeAwayEquiv G T p x).1,
        rationalAwayScalarAction G T p (rationalScalarRestrictAway p a)
          (rationalPrimeAwayEquiv G T p x).2) :=
  Prod.ext (rationalFullToPrime_scalarAction G T p a x)
    (rationalRestrictAway_scalarAction G T p a x)

end Langlands.GroupScheme.Tate.PrimeComparison
