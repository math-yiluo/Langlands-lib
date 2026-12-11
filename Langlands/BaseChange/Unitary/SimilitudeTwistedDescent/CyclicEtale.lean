import Langlands.BaseChange.CyclicSemilinearDeterminant
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.OrzechProperty

/-! # Semilinear determinants over cyclic étale algebras

For a cyclic algebra `E/F` (`IsCyclicAlgebra σ l`, so `E` is a finite reduced commutative
`F`-algebra, not necessarily a field), the map `E ⊗[F] E → (Fin l → E)`,
`a ⊗ b ↦ (a σ^i(b))_i`, is bijective. As a consequence, the determinant over `F` of
`1 - A ∘ σ` on `ι → E` is the determinant over `E` of `1 - A σ(A) ⋯ σ^(l-1)(A)`. -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct Matrix

namespace Langlands.Algebra

universe u v

variable {K : Type u} [CommRing K] {V : Type v} [AddCommGroup V] [Module K V]

private def splitLast' (n : ℕ) : (Fin (n + 1) → V) ≃ₗ[K] (Fin n → V) × V where
  toFun x := (fun i => x i.castSucc, x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv x := Fin.snoc_init_self x
  right_inv x := by
    apply Prod.ext
    · exact @Fin.init_snoc n (fun _ => V) x.2 x.1
    · exact @Fin.snoc_last n (fun _ => V) x.2 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {W : Type*} [AddCommGroup W] [Module K W]

private def upperBlock' (a : Module.End K V) (b : W →ₗ[K] V) (d : Module.End K W) :
    Module.End K (V × W) :=
  ((a.comp (LinearMap.fst K V W)) + b.comp (LinearMap.snd K V W)).prod
    (d.comp (LinearMap.snd K V W))

private def lowerBlock' (a : Module.End K V) (c : V →ₗ[K] W) (d : Module.End K W) :
    Module.End K (V × W) :=
  (a.comp (LinearMap.fst K V W)).prod
    ((c.comp (LinearMap.fst K V W)) + d.comp (LinearMap.snd K V W))

private theorem det_upperBlock' [Module.Free K V] [Module.Finite K V] [Module.Free K W]
    [Module.Finite K W] (a : Module.End K V) (b : W →ₗ[K] V) (d : Module.End K W) :
    (upperBlock' a b d).det = a.det * d.det := by
  classical
  let v := Module.Free.chooseBasis K V
  let w := Module.Free.chooseBasis K W
  have hm : LinearMap.toMatrix (v.prod w) (v.prod w) (upperBlock' a b d) =
      Matrix.fromBlocks (LinearMap.toMatrix v v a) (LinearMap.toMatrix w v b) 0
        (LinearMap.toMatrix w w d) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix_apply', upperBlock']
  rw [← LinearMap.det_toMatrix (v.prod w), hm, Matrix.det_fromBlocks_zero₂₁,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

private theorem det_lowerBlock' [Module.Free K V] [Module.Finite K V] [Module.Free K W]
    [Module.Finite K W] (a : Module.End K V) (c : V →ₗ[K] W) (d : Module.End K W) :
    (lowerBlock' a c d).det = a.det * d.det := by
  let e := LinearEquiv.prodComm K V W
  have he : (e : V × W →ₗ[K] W × V).comp ((lowerBlock' a c d).comp e.symm.toLinearMap) =
      upperBlock' d c a := by
    ext p <;> simp [e, lowerBlock', upperBlock', add_comm]
  rw [← LinearMap.det_conj _ e, he, det_upperBlock', mul_comm]

/-- The weighted cyclic shift `x ↦ (x i - A i (x (i + 1)))_i` over a commutative ring. -/
def weightedCycleDefect' {d : ℕ} (A : Fin d → Module.End K V) :
    Module.End K (Fin d → V) where
  toFun x i := x i - A i (x (finRotate d i))
  map_add' x y := by
    funext i
    simp [add_sub_add_comm]
  map_smul' c x := by
    funext i
    simp [smul_sub]

@[simp]
theorem weightedCycleDefect'_apply {d : ℕ} (A : Fin d → Module.End K V)
    (x : Fin d → V) (i : Fin d) : weightedCycleDefect' A x i = x i - A i (x (finRotate d i)) :=
  rfl

/-- Over a commutative ring and on a finite free module, the determinant of the weighted cyclic
defect is the determinant of the defect of the ordered product of the weights. -/
theorem det_weightedCycleDefect' [Module.Free K V] [Module.Finite K V] {d : ℕ}
    (A : Fin (d + 1) → Module.End K V) :
    (weightedCycleDefect' A).det = LinearMap.det (1 - (List.ofFn A).prod) := by
  induction d with
  | zero =>
    let e := LinearEquiv.funUnique (Fin 1) K V
    have he : (e : (Fin 1 → V) →ₗ[K] V).comp ((weightedCycleDefect' A).comp e.symm.toLinearMap) =
        1 - A 0 := by
      ext x
      change weightedCycleDefect' A (fun _ => x) 0 = x - A 0 x
      rw [weightedCycleDefect'_apply]
    rw [← LinearMap.det_conj _ e, he, List.ofFn_succ, List.ofFn_zero, List.prod_singleton]
  | succ d ih =>
    let A' : Fin (d + 1) → Module.End K V :=
      Fin.snoc (fun i : Fin d => A i.castSucc.castSucc)
        (A (Fin.last d).castSucc * A (Fin.last (d + 1)))
    have hp : (List.ofFn A').prod = (List.ofFn A).prod := by
      simp only [List.ofFn_succ', List.prod_concat, A', Fin.snoc_castSucc, Fin.snoc_last, mul_assoc]
    let e := splitLast' (K := K) (V := V) (d + 1)
    let D := e.toLinearMap.comp ((weightedCycleDefect' A).comp e.symm.toLinearMap)
    let f : (Fin (d + 1) → V) →ₗ[K] V := (A (Fin.last (d + 1))).comp (LinearMap.proj 0)
    let g : V →ₗ[K] (Fin (d + 1) → V) :=
      LinearMap.pi fun i => if i = Fin.last d then -(A (Fin.last d).castSucc) else 0
    have hstep : D.comp (lowerBlock' LinearMap.id f LinearMap.id) =
        upperBlock' (weightedCycleDefect' A') g LinearMap.id := by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      change (let z := Fin.snoc x (A (Fin.last (d + 1)) (x 0) + y);
        ((fun i => weightedCycleDefect' A z i.castSucc),
          weightedCycleDefect' A z (Fin.last (d + 1)))) =
        (weightedCycleDefect' A' x + g y, y)
      dsimp only
      apply Prod.ext
      · funext i
        change weightedCycleDefect' A (Fin.snoc x (A (Fin.last (d + 1)) (x 0) + y)) i.castSucc =
          weightedCycleDefect' A' x i +
            (if i = Fin.last d then -(A (Fin.last d).castSucc) else 0) y
        rw [weightedCycleDefect'_apply, weightedCycleDefect'_apply, Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have hr : finRotate (d + 2) (Fin.last d).castSucc = Fin.last (d + 1) := by
            apply Fin.ext
            rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last _)]
            rfl
          rw [ite_eq_left rfl, finRotate_last, hr, Fin.snoc_last]
          simp only [A', Fin.snoc_last, Module.End.mul_apply, LinearMap.neg_apply, map_add]
          abel
        · have hr : finRotate (d + 2) j.castSucc.castSucc =
              (finRotate (d + 1) j.castSucc).castSucc := by
            apply Fin.ext
            simp only [Fin.val_castSucc, coe_finRotate_of_ne_last (Fin.castSucc_ne_last _)]
          rw [hr, Fin.snoc_castSucc]
          simp [A', Fin.castSucc_ne_last]
      · simp [Fin.snoc_apply_zero]
    have hd := congrArg (fun L : Module.End K ((Fin (d + 1) → V) × V) => L.det) hstep
    simp only [LinearMap.det_comp, det_lowerBlock', det_upperBlock', LinearMap.det_id,
      mul_one] at hd
    change LinearMap.det
      (e.toLinearMap.comp ((weightedCycleDefect' A).comp e.symm.toLinearMap)) = _ at hd
    rw [LinearMap.det_conj] at hd
    rw [hd, ih, hp]

end Langlands.Algebra

namespace Langlands.BaseChange

universe u v w

variable {F : Type u} [Field F] {E : Type v} [CommRing E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {l : ℕ}

/-! ### Transitivity on maximal ideals -/

/-- In a cyclic algebra, an element all of whose `σ`-translates lie in one maximal ideal
is zero: the `σ`-translates of a maximal ideal are all the maximal ideals. -/
theorem IsCyclicAlgebra.eq_zero_of_forall_pow_mem (h : IsCyclicAlgebra σ l) (p : Ideal E)
    [hp : p.IsMaximal] (x : E) (hx : ∀ i : ℕ, (σ ^ i) x ∈ p) : x = 0 := by
  classical
  have : Module.Finite F E := h.1
  have : IsReduced E := h.2.2.1
  have : IsArtinianRing E := IsArtinianRing.of_finite F E
  have hl : 0 < l := h.pos
  -- The `σ`-translates of `p`.
  let Q (i : ℕ) : Ideal E := Ideal.comap ((σ ^ i : E ≃ₐ[F] E) : E →+* E) p
  have hQ (i : ℕ) (y : E) : y ∈ Q i ↔ (σ ^ i) y ∈ p := Iff.rfl
  have hpow (i : ℕ) : σ ^ (i + l) = σ ^ i := by rw [pow_add, h.pow_eq_one, mul_one]
  let O : Set (MaximalSpectrum E) := {q | ∃ i : ℕ, q.asIdeal = Q i}
  -- A maximal ideal is in `O` iff its pullback along `σ` is.
  have hO (q : MaximalSpectrum E) (y : E) :
      (σ y ∈ q.asIdeal ↔ y ∈ Ideal.comap ((σ : E ≃ₐ[F] E) : E →+* E) q.asIdeal) := Iff.rfl
  let qσ (q : MaximalSpectrum E) : MaximalSpectrum E :=
    ⟨Ideal.comap ((σ : E ≃ₐ[F] E) : E →+* E) q.asIdeal,
      Ideal.comap_isMaximal_of_surjective _ σ.surjective⟩
  have hqσ (q : MaximalSpectrum E) : qσ q ∈ O ↔ q ∈ O := by
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨i + l - 1, ?_⟩
      ext y
      have hi' : σ (σ⁻¹ y) ∈ q.asIdeal ↔ σ⁻¹ y ∈ Q i :=
        Iff.of_eq (congrArg (fun I : Ideal E => σ⁻¹ y ∈ I) hi)
      change y ∈ q.asIdeal ↔ (σ ^ (i + l - 1)) y ∈ p
      have hy : σ (σ⁻¹ y) = y := by
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [hy] at hi'
      rw [hi', hQ]
      have : (σ ^ i) (σ⁻¹ y) = (σ ^ (i + l - 1)) y := by
        have hsplit : σ ^ (i + l) = σ ^ (i + l - 1) * σ := by
          rw [← pow_succ]; congr 1; omega
        rw [← hpow i, hsplit, AlgEquiv.mul_apply, hy]
      rw [this]
    · rintro ⟨i, hi⟩
      refine ⟨i + 1, ?_⟩
      ext y
      change σ y ∈ q.asIdeal ↔ (σ ^ (i + 1)) y ∈ p
      rw [hi, hQ, pow_succ, AlgEquiv.mul_apply]
  -- The idempotent of the orbit `O`.
  let e : E := (IsArtinianRing.equivPi E).symm (fun q => if q ∈ O then 1 else 0)
  have he (q : MaximalSpectrum E) :
      (Ideal.Quotient.mk q.asIdeal e) = if q ∈ O then 1 else 0 := by
    have := congrFun ((IsArtinianRing.equivPi E).apply_symm_apply
      (fun q => if q ∈ O then 1 else 0)) q
    rw [IsArtinianRing.equivPi_apply] at this
    exact this
  have he1 (q : MaximalSpectrum E) (hq : q ∈ O) : e - 1 ∈ q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, he, ite_eq_left hq, map_one, sub_self]
  have he0 (q : MaximalSpectrum E) (hq : q ∉ O) : e ∈ q.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, he, ite_eq_right hq]
  -- An element in every maximal ideal is zero.
  have hzero (y : E) (hy : ∀ q : MaximalSpectrum E, y ∈ q.asIdeal) : y = 0 := by
    apply (IsArtinianRing.equivPi E).injective
    funext q
    rw [IsArtinianRing.equivPi_apply, map_zero]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hy q)
  -- The idempotent is fixed by `σ`.
  have hfix : σ e = e := by
    rw [← sub_eq_zero]
    apply hzero
    intro q
    by_cases hq : q ∈ O
    · have h1 : σ e - 1 ∈ q.asIdeal := by
        have : e - 1 ∈ (qσ q).asIdeal := he1 (qσ q) ((hqσ q).mpr hq)
        change σ (e - 1) ∈ q.asIdeal at this
        rwa [map_sub, map_one] at this
      have := q.asIdeal.sub_mem h1 (he1 q hq)
      rwa [sub_sub_sub_cancel_right] at this
    · have h0 : σ e ∈ q.asIdeal := he0 (qσ q) (fun h' => hq ((hqσ q).mp h'))
      exact q.asIdeal.sub_mem h0 (he0 q hq)
  obtain ⟨c, hc⟩ := h.2.2.2.2 e hfix
  have hidem : IsIdempotentElem e := by
    apply (IsArtinianRing.equivPi E).injective
    funext q
    rw [map_mul, Pi.mul_apply, IsArtinianRing.equivPi_apply, he]
    split_ifs <;> simp
  have hpO : (⟨p, hp⟩ : MaximalSpectrum E) ∈ O := ⟨0, by
    change p = Ideal.comap ((σ ^ 0 : E ≃ₐ[F] E) : E →+* E) p
    rw [pow_zero]
    rfl⟩
  have hc1 : e = 1 := by
    rw [← hc] at hidem ⊢
    have hinj : Function.Injective (algebraMap F E) := by
      have : Nontrivial E := by
        by_contra hn
        rw [not_nontrivial_iff_subsingleton] at hn
        exact hp.ne_top (Subsingleton.elim _ _)
      exact (algebraMap F E).injective
    have hcc : c * c = c := hinj (by rw [map_mul]; exact hidem)
    have hcc' : c * (c - 1) = 0 := by rw [mul_sub, mul_one, hcc, sub_self]
    rcases mul_eq_zero.mp hcc' with h0 | h1
    · exfalso
      have := he1 _ hpO
      rw [← hc, h0, map_zero, zero_sub] at this
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ this (isUnit_one.neg))
    · rw [sub_eq_zero.mp h1, map_one]
  -- Every maximal ideal lies in the orbit.
  have hall (q : MaximalSpectrum E) : q ∈ O := by
    by_contra hq
    have := he0 q hq
    rw [hc1] at this
    exact q.isMaximal.ne_top (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  apply hzero
  intro q
  obtain ⟨i, hi⟩ := hall q
  rw [hi]
  exact hx i

/-- For distinct exponents below the order, the differences `σ^i(b) - σ^j(b)` generate the
unit ideal. -/
theorem IsCyclicAlgebra.span_pow_sub_pow_eq_top (h : IsCyclicAlgebra σ l) {i j : ℕ}
    (hi : i < l) (hj : j < l) (hij : i ≠ j) :
    Ideal.span (Set.range fun b : E => (σ ^ i) b - (σ ^ j) b) = ⊤ := by
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne
  have hmem (b : E) : (σ ^ i) b - (σ ^ j) b ∈ p := hle (Ideal.subset_span ⟨b, rfl⟩)
  have heq : σ ^ i = σ ^ j := by
    ext b
    rw [← sub_eq_zero]
    apply h.eq_zero_of_forall_pow_mem p
    intro t
    have hc (k : ℕ) : (σ ^ t) ((σ ^ k) b) = (σ ^ k) ((σ ^ t) b) := by
      rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_add, ← pow_add, add_comm]
    rw [map_sub, hc, hc]
    exact hmem _
  apply hij
  apply pow_injOn_Iio_orderOf (x := σ) _ _ heq
  · simpa [h.2.2.2.1] using hi
  · simpa [h.2.2.2.1] using hj

/-! ### The cyclic splitting of `E ⊗[F] E` -/

variable (σ l) in
/-- The algebra map `E ⊗[F] E → (Fin l → E)`, `a ⊗ b ↦ (a σ^i(b))_i`. -/
def cyclicTensorHom : E ⊗[F] E →ₐ[E] (Fin l → E) :=
  AlgHom.liftEquiv F E E (Fin l → E) (AlgHom.pi fun i : Fin l => (σ ^ (i : ℕ)).toAlgHom)

@[simp]
theorem cyclicTensorHom_tmul (a b : E) (i : Fin l) :
    cyclicTensorHom σ l (a ⊗ₜ b) i = a * (σ ^ (i : ℕ)) b := rfl

theorem IsCyclicAlgebra.surjective_cyclicTensorHom (h : IsCyclicAlgebra σ l) :
    Function.Surjective (cyclicTensorHom σ l) := by
  classical
  let Φ := cyclicTensorHom σ l
  -- For `j ≠ k`, an element with value `1` at `k` and `0` at `j`.
  have hsep (k j : Fin l) (hkj : k ≠ j) : ∃ t : E ⊗[F] E, Φ t k = 1 ∧ Φ t j = 0 := by
    have h1 : (1 : E) ∈ Ideal.span (Set.range fun b : E => (σ ^ (k : ℕ)) b - (σ ^ (j : ℕ)) b) := by
      rw [h.span_pow_sub_pow_eq_top k.isLt j.isLt (fun e => hkj (Fin.ext e))]
      trivial
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp h1
    refine ⟨c.sum fun b a => a ⊗ₜ b - (a * (σ ^ (j : ℕ)) b) ⊗ₜ (1 : E), ?_, ?_⟩
    · refine Eq.trans ?_ hc
      rw [map_finsuppSum, Finsupp.sum, Finset.sum_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Φ, map_sub, Pi.sub_apply, cyclicTensorHom_tmul, map_one, mul_one, smul_eq_mul,
        mul_sub]
    · rw [map_finsuppSum, Finsupp.sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [Φ, map_sub, Pi.sub_apply, cyclicTensorHom_tmul, map_one, mul_one, sub_self]
  choose t ht using hsep
  -- The standard idempotents lie in the range.
  let T (k j : Fin l) : Fin l → E := if hkj : k = j then 1 else Φ (t k j hkj)
  have hT (k j : Fin l) : T k j ∈ Φ.range := by
    by_cases hkj : k = j
    · simp only [T, dite_eq_left hkj]
      exact Subalgebra.one_mem _
    · simp only [T, dite_eq_right hkj]
      exact ⟨_, rfl⟩
  have hTk (k j : Fin l) : T k j k = 1 := by
    by_cases hkj : k = j
    · simp only [T, dite_eq_left hkj, Pi.one_apply]
    · simp only [T, dite_eq_right hkj]
      exact (ht k j hkj).1
  have hsingle (k : Fin l) : (Pi.single k 1 : Fin l → E) ∈ Φ.range := by
    have hprod : (∏ j, T k j) = Pi.single k 1 := by
      funext i
      rw [Finset.prod_apply]
      by_cases hik : i = k
      · subst hik
        rw [Pi.single_eq_same]
        exact Finset.prod_eq_one fun j _ => hTk i j
      · rw [Pi.single_eq_of_ne hik]
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        have hki : k ≠ i := fun e => hik e.symm
        simp only [T, dite_eq_right hki]
        exact (ht k i hki).2
    rw [← hprod]
    exact Subalgebra.prod_mem _ fun j _ => hT k j
  intro v
  have hv : v = ∑ k, v k • (Pi.single k 1 : Fin l → E) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hmem : v ∈ Φ.range := by
    rw [hv]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (hsingle k) _
  obtain ⟨x, hx⟩ := hmem
  exact ⟨x, hx⟩

/-- The cyclic splitting map is bijective: a surjective endomorphism of a finite free module
over a commutative ring is injective, and both sides are free of rank `l` over `E`. -/
theorem IsCyclicAlgebra.bijective_cyclicTensorHom (h : IsCyclicAlgebra σ l) :
    Function.Bijective (cyclicTensorHom σ l) := by
  have : Module.Finite F E := h.1
  let b : Module.Basis (Fin l) F E := Module.finBasisOfFinrankEq F E h.2.1
  let c := (Algebra.TensorProduct.basis E b).equivFun.symm
  let g : (Fin l → E) →ₗ[E] (Fin l → E) :=
    (cyclicTensorHom σ l).toLinearMap.comp c.toLinearMap
  have hg : Function.Surjective g := h.surjective_cyclicTensorHom.comp c.surjective
  have hinj : Function.Injective g := OrzechProperty.injective_of_surjective_endomorphism g hg
  refine ⟨fun x y hxy => ?_, h.surjective_cyclicTensorHom⟩
  have hxy' : g (c.symm x) = g (c.symm y) := by
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
    exact hxy
  simpa using hinj hxy'

/-- The cyclic splitting `E ⊗[F] E ≃ (Fin l → E)` as an isomorphism of `E`-algebras. -/
def IsCyclicAlgebra.cyclicTensorEquiv (h : IsCyclicAlgebra σ l) :
    E ⊗[F] E ≃ₐ[E] (Fin l → E) :=
  AlgEquiv.ofBijective (cyclicTensorHom σ l) h.bijective_cyclicTensorHom

/-- The `E`-coordinates `E ⊗[F] (ι → E) ≃ (Fin l → ι → E)`, `c ⊗ x ↦ (c σ^i(x j))_(i, j)`. -/
def IsCyclicAlgebra.cyclicEtaleCoordinates (h : IsCyclicAlgebra σ l) (ι : Type w) [Fintype ι]
    [DecidableEq ι] : (E ⊗[F] (ι → E)) ≃ₗ[E] (Fin l → ι → E) :=
  let swap : (ι → Fin l → E) ≃ₗ[E] (Fin l → ι → E) :=
    { toFun := fun x i j => x j i
      invFun := fun x j i => x i j
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (TensorProduct.piRight F E E (fun _ : ι => E)).trans
    ((LinearEquiv.piCongrRight (fun _ : ι => h.cyclicTensorEquiv.toLinearEquiv)).trans swap)

theorem IsCyclicAlgebra.cyclicEtaleCoordinates_tmul (h : IsCyclicAlgebra σ l) {ι : Type w}
    [Fintype ι] [DecidableEq ι] (c : E) (x : ι → E) (i : Fin l) (j : ι) :
    h.cyclicEtaleCoordinates ι (c ⊗ₜ x) i j = c * (σ ^ (i : ℕ)) (x j) := rfl

/-! ### The semilinear determinant -/

variable (σ) in
/-- Apply an algebra automorphism to each coordinate, as a base-field linear map. -/
def coordinateAut (ι : Type w) : Module.End F (ι → E) :=
  LinearMap.pi fun i => σ.toLinearMap.comp (LinearMap.proj i)

@[simp]
theorem coordinateAut_apply {ι : Type w} (x : ι → E) (i : ι) :
    coordinateAut σ ι x i = σ (x i) := rfl

private theorem pow_finRotate_apply' {d : ℕ} (h : IsCyclicAlgebra σ (d + 1))
    (i : Fin (d + 1)) (x : E) :
    (σ ^ ((finRotate (d + 1) i) : ℕ)) x = (σ ^ (i : ℕ)) (σ x) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [finRotate_last]
    change (σ ^ 0) x = (σ ^ d) (σ x)
    rw [← AlgEquiv.mul_apply, ← pow_succ, h.pow_eq_one, pow_zero]
  · rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last j), pow_succ, AlgEquiv.mul_apply]

/-- For a cyclic algebra `E/F` (a finite étale algebra, not necessarily a field), the
determinant over `F` of `1 - A ∘ σ` on `ι → E`, viewed in `E`, is the determinant of
`1 - A σ(A) ⋯ σ^(l-1)(A)`. The list product is ordered from exponent zero to `l - 1`. -/
theorem IsCyclicAlgebra.det_semilinearDefect (h : IsCyclicAlgebra σ l)
    {ι : Type w} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι E) :
    algebraMap F E (LinearMap.det (1 - (Matrix.toLinAlgEquiv' A).restrictScalars F *
      coordinateAut σ ι)) =
    Matrix.det (1 - ((List.range l).map fun i => A.map (σ ^ i : E ≃ₐ[F] E)).prod) := by
  have : Module.Finite F E := h.1
  have : Module.Finite F (ι → E) := Module.Finite.trans E (ι → E)
  cases l with
  | zero => exact (Nat.not_lt_zero _ h.pos).elim
  | succ d =>
    let D : Module.End F (ι → E) :=
      1 - (Matrix.toLinAlgEquiv' A).restrictScalars F * coordinateAut σ ι
    let e := h.cyclicEtaleCoordinates ι
    let W : Fin (d + 1) → Module.End E (ι → E) :=
      fun i => Matrix.toLinAlgEquiv' (A.map (σ ^ (i : ℕ) : E ≃ₐ[F] E))
    have hD : e.toLinearMap.comp (D.baseChange E) =
        (Langlands.Algebra.weightedCycleDefect' W).comp e.toLinearMap := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul c x =>
        funext i j
        simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, e,
          LinearEquiv.coe_coe, IsCyclicAlgebra.cyclicEtaleCoordinates_tmul,
          Langlands.Algebra.weightedCycleDefect'_apply]
        change c * (σ ^ (i : ℕ)) (x j - (A *ᵥ fun k => σ (x k)) j) =
          c * (σ ^ (i : ℕ)) (x j) -
            ((A.map (σ ^ (i : ℕ) : E ≃ₐ[F] E)) *ᵥ fun k =>
              c * (σ ^ ((finRotate (d + 1) i) : ℕ)) (x k)) j
        simp only [map_sub, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply,
          pow_finRotate_apply' h, mul_sub, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        ring
    have hc : e.toLinearMap.comp ((D.baseChange E).comp e.symm.toLinearMap) =
        Langlands.Algebra.weightedCycleDefect' W := by
      apply LinearMap.ext
      intro z
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
        DFunLike.congr_fun hD (e.symm z)
    let L := (List.range (d + 1)).map fun i => A.map (σ ^ i : E ≃ₐ[F] E)
    have hp : (List.ofFn W).prod = Matrix.toLinAlgEquiv' L.prod := by
      rw [map_list_prod]
      congr 1
      have hrange : (List.finRange (d + 1)).map (fun i : Fin (d + 1) => (i : ℕ)) =
          List.range (d + 1) := by simp
      simp only [L, ← hrange, List.map_map, List.ofFn_eq_map, W]
      rfl
    change algebraMap F E D.det = Matrix.det (1 - L.prod)
    calc
      _ = (D.baseChange E).det := (LinearMap.det_baseChange D).symm
      _ = (Langlands.Algebra.weightedCycleDefect' W).det := by rw [← hc, LinearMap.det_conj]
      _ = Matrix.det (1 - L.prod) := by
        rw [Langlands.Algebra.det_weightedCycleDefect', hp, ← map_one Matrix.toLinAlgEquiv',
          ← map_sub]
        exact LinearMap.det_toLin' (1 - L.prod)

end Langlands.BaseChange
