import Langlands.Global.PrimeToFiniteAdeles
import Langlands.Global.FiniteAdeleSplit
import Langlands.AbelianScheme.Tate.AdelicPrimeScalars
import Langlands.AbelianScheme.Tate.AwayRationalScalars
import Langlands.Algebra.PadicLatticeDescent

/-! # Coordinates of prime-to-`p` finite-adelic tensors

For a finite basis `b` of a rational vector space `V`, a tensor in `𝔸^p_f ⊗ V` is determined
by its local tensors at the retained places, and an eventually integral family of local tensors
comes from a unique such tensor. The same holds after identifying each completion with the
`ℓ`-adic field of its prime, with integrality expressed through `padicSpan`. Every prime-to-`p`
scalar comparison has the evaluation maps as its `ℓ`-adic projections.
-/

noncomputable section

set_option autoImplicit false

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

open Filter NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped TensorProduct

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

variable (p : ℕ) {V : Type*} [AddCommGroup V] [Module ℚ V]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ V)

/-- Evaluation of a prime-to-`p` finite adele at a retained place. -/
def eval (v : PrimeToFinitePlace p) : PrimeToFiniteAdeles p →ₐ[ℚ] FiniteCompletion ℚ v.1 where
  toRingHom := RestrictedProduct.evalRingHom (fun v : PrimeToFinitePlace p => FiniteCompletion ℚ v.1) v
  commutes' _ := rfl

/-- Evaluation in the scalar factor of a prime-to-`p` finite-adelic tensor. -/
def evalTensor (v : PrimeToFinitePlace p) :
    PrimeToFiniteAdeles p ⊗[ℚ] V →ₗ[ℚ] FiniteCompletion ℚ v.1 ⊗[ℚ] V :=
  (eval p v).toLinearMap.rTensor V

omit [Fintype ι] in
theorem repr_evalTensor (v : PrimeToFinitePlace p) (x : PrimeToFiniteAdeles p ⊗[ℚ] V) (i : ι) :
    (b.baseChange (FiniteCompletion ℚ v.1)).repr (evalTensor p v x) i =
      eval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [evalTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Module.Basis.baseChange_repr_tmul]
    exact ((eval p v).toLinearMap.map_smul _ r).symm
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- A local family of tensors whose basis coordinates are integral at almost every place. -/
def EventuallyIntegral (z : ∀ v : PrimeToFinitePlace p, FiniteCompletion ℚ v.1 ⊗[ℚ] V) : Prop :=
  ∀ᶠ v : PrimeToFinitePlace p in cofinite, ∀ i,
    (b.baseChange (FiniteCompletion ℚ v.1)).repr (z v) i ∈ v.1.adicCompletionIntegers ℚ

omit [Fintype ι] in
include b in
/-- The evaluations jointly distinguish prime-to-`p` finite-adelic tensors. -/
theorem ext_evalTensor {x y : PrimeToFiniteAdeles p ⊗[ℚ] V}
    (h : ∀ v, evalTensor p v x = evalTensor p v y) : x = y := by
  apply (b.baseChange (PrimeToFiniteAdeles p)).repr.injective
  apply Finsupp.ext
  intro i
  apply RestrictedProduct.ext
  intro v
  change eval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr x i) =
    eval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr y i)
  rw [← repr_evalTensor, ← repr_evalTensor, h v]

/-- Assemble eventually integral basis coordinates into a prime-to-`p` finite-adelic tensor. -/
def ofCoordinates (z : ∀ v : PrimeToFinitePlace p, FiniteCompletion ℚ v.1 ⊗[ℚ] V)
    (h : EventuallyIntegral p b z) : PrimeToFiniteAdeles p ⊗[ℚ] V :=
  (b.baseChange (PrimeToFiniteAdeles p)).equivFun.symm
    (fun i => ⟨fun v => (b.baseChange (FiniteCompletion ℚ v.1)).repr (z v) i,
      h.mono fun _ hv => hv i⟩)

@[simp]
theorem evalTensor_ofCoordinates (z : ∀ v : PrimeToFinitePlace p, FiniteCompletion ℚ v.1 ⊗[ℚ] V)
    (h : EventuallyIntegral p b z) (v : PrimeToFinitePlace p) :
    evalTensor p v (ofCoordinates p b z h) = z v := by
  apply (b.baseChange (FiniteCompletion ℚ v.1)).repr.injective
  apply Finsupp.ext
  intro i
  rw [repr_evalTensor]
  let a : ι → PrimeToFiniteAdeles p := fun j =>
    ⟨fun w => (b.baseChange (FiniteCompletion ℚ w.1)).repr (z w) j, h.mono fun _ hw => hw j⟩
  change eval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr
    ((b.baseChange (PrimeToFiniteAdeles p)).equivFun.symm a) i) = _
  simp only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The local tensors of a prime-to-`p` finite-adelic tensor are integral almost everywhere. -/
theorem eventuallyIntegral_evalTensor (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    EventuallyIntegral p b (fun v => evalTensor p v x) := by
  apply eventually_all.mpr
  intro i
  simp only [repr_evalTensor]
  exact ((b.baseChange (PrimeToFiniteAdeles p)).repr x i).2

/-! ### Coordinates in the `ℓ`-adic fields -/

/-- The rational prime below a retained place. -/
abbrev placePrime (v : PrimeToFinitePlace p) : Nat.Primes :=
  Rat.HeightOneSpectrum.primesEquiv v.1

/-- The prime below a retained place does not divide `p`. -/
theorem coprime_placePrime (v : PrimeToFinitePlace p) : Nat.Coprime (placePrime p v) p := by
  rw [Nat.Prime.coprime_iff_not_dvd (placePrime p v).2]
  intro hdvd
  apply v.2
  obtain ⟨x, hx, hxp⟩ := (Ideal.mem_map_of_equiv _ _).mp
    ((Rat.HeightOneSpectrum.natGenerator_dvd_iff v.1).mp hdvd)
  have : x = (p : 𝓞 ℚ) := (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).injective (by simpa using hxp)
  exact this ▸ hx

/-- The completion at a retained place, identified with the `ℓ`-adic field of its prime. -/
def placeEquiv (v : PrimeToFinitePlace p) :
    FiniteCompletion ℚ v.1 ≃ₐ[ℚ] ℚ_[placePrime p v] :=
  { (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1).toRingEquiv with
    commutes' := fun q => (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1).commutes q }

theorem placeEquiv_apply (v : PrimeToFinitePlace p) (y : FiniteCompletion ℚ v.1) :
    placeEquiv p v y = Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1 y := rfl

/-- The identification of a retained completion with the `ℓ`-adic field matches the integers. -/
theorem placeEquiv_mem_range_iff (v : PrimeToFinitePlace p) (y : FiniteCompletion ℚ v.1) :
    placeEquiv p v y ∈ (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v]).range ↔
      y ∈ v.1.adicCompletionIntegers ℚ := by
  have hrange (z : ℚ_[placePrime p v]) :
      z ∈ (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v]).range ↔
        z ∈ PadicInt.subring (placePrime p v) :=
    ⟨fun ⟨r, hr⟩ => hr ▸ r.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  rw [hrange]
  constructor
  · intro hy
    obtain ⟨w, hw, hwy⟩ := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v.1).surjOn hy
    rwa [(Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1).injective hwy] at hw
  · intro hy
    exact (Rat.HeightOneSpectrum.adicCompletion.padicEquiv_bijOn v.1).mapsTo hy

/-- Evaluation of a prime-to-`p` finite adele in the `ℓ`-adic field of a retained place. -/
def padicEval (v : PrimeToFinitePlace p) : PrimeToFiniteAdeles p →ₐ[ℚ] ℚ_[placePrime p v] :=
  (placeEquiv p v).toAlgHom.comp (eval p v)

theorem padicEval_apply (v : PrimeToFinitePlace p) (a : PrimeToFiniteAdeles p) :
    padicEval p v a = Rat.HeightOneSpectrum.adicCompletion.padicEquiv v.1 (a v) := rfl

/-- Evaluation of a prime-to-`p` finite-adelic tensor in the `ℓ`-adic field of a retained
place. -/
def padicEvalTensor (v : PrimeToFinitePlace p) :
    PrimeToFiniteAdeles p ⊗[ℚ] V →ₗ[ℚ] ℚ_[placePrime p v] ⊗[ℚ] V :=
  (padicEval p v).toLinearMap.rTensor V

omit [Fintype ι] in
theorem repr_padicEvalTensor (v : PrimeToFinitePlace p) (x : PrimeToFiniteAdeles p ⊗[ℚ] V)
    (i : ι) :
    (b.baseChange ℚ_[placePrime p v]).repr (padicEvalTensor p v x) i =
      padicEval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    simp only [padicEvalTensor, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      Module.Basis.baseChange_repr_tmul]
    exact ((padicEval p v).toLinearMap.map_smul _ r).symm
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- Membership in the `ℤ_ℓ`-span of the lattice spanned by a basis is integrality of the
basis coordinates. -/
theorem mem_padicSpan_iff (ℓ : ℕ) [Fact ℓ.Prime] (y : ℚ_[ℓ] ⊗[ℚ] V) :
    y ∈ Algebra.PadicLattice.padicSpan ℓ (TensorProduct.mk ℚ ℚ_[ℓ] V 1)
        (Submodule.span ℤ (Set.range b)) ↔
      ∀ i, (b.baseChange ℚ_[ℓ]).repr y i ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range := by
  constructor
  · intro hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      rw [SetLike.mem_coe] at ha
      intro i
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨j, rfl⟩ := ha
        classical
        rw [TensorProduct.mk_apply, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
          Finsupp.single_apply]
        split_ifs
        · rw [one_smul]; exact ⟨1, map_one _⟩
        · rw [zero_smul]; exact ⟨0, map_zero _⟩
      | zero => rw [map_zero, map_zero, Finsupp.zero_apply]; exact ⟨0, map_zero _⟩
      | add a c _ _ ha hc =>
        rw [map_add, map_add, Finsupp.add_apply]; exact Subring.add_mem _ ha hc
      | smul n a _ ha =>
        rw [map_zsmul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul]
        exact Subring.mul_mem _ ⟨n, map_intCast _ n⟩ ha
    | zero => intro i; rw [map_zero, Finsupp.zero_apply]; exact ⟨0, map_zero _⟩
    | add y z _ _ hy hz =>
      intro i; rw [map_add, Finsupp.add_apply]; exact Subring.add_mem _ (hy i) (hz i)
    | smul r y _ hy =>
      intro i
      rw [← algebraMap_smul ℚ_[ℓ] r y, map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact Subring.mul_mem _ ⟨r, rfl⟩ (hy i)
  · intro hy
    rw [← (b.baseChange ℚ_[ℓ]).sum_repr y]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨r, hr⟩ := hy i
    have hb : (b.baseChange ℚ_[ℓ]) i = TensorProduct.mk ℚ ℚ_[ℓ] V 1 (b i) := by
      rw [Module.Basis.baseChange_apply, TensorProduct.mk_apply]
    rw [← hr, hb, algebraMap_smul]
    exact Submodule.smul_mem _ r
      (Submodule.subset_span ⟨b i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩)

/-- The `ℓ`-adic tensor of a prime-to-`p` finite-adelic tensor lies in the `ℤ_ℓ`-span of the
basis lattice exactly when its basis coordinates are integral at the place. -/
theorem padicEvalTensor_mem_padicSpan_iff (v : PrimeToFinitePlace p)
    (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    padicEvalTensor p v x ∈ Algebra.PadicLattice.padicSpan (placePrime p v)
        (TensorProduct.mk ℚ ℚ_[placePrime p v] V 1) (Submodule.span ℤ (Set.range b)) ↔
      ∀ i, (b.baseChange (PrimeToFiniteAdeles p)).repr x i v ∈
        v.1.adicCompletionIntegers ℚ := by
  rw [mem_padicSpan_iff]
  simp only [repr_padicEvalTensor]
  exact forall_congr' fun i => placeEquiv_mem_range_iff p v _

omit [Fintype ι] in
include b in
/-- The `ℓ`-adic evaluations jointly distinguish prime-to-`p` finite-adelic tensors. -/
theorem ext_padicEvalTensor {x y : PrimeToFiniteAdeles p ⊗[ℚ] V}
    (h : ∀ v, padicEvalTensor p v x = padicEvalTensor p v y) : x = y := by
  apply (b.baseChange (PrimeToFiniteAdeles p)).repr.injective
  apply Finsupp.ext
  intro i
  apply RestrictedProduct.ext
  intro v
  apply (placeEquiv p v).injective
  change padicEval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr x i) =
    padicEval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr y i)
  rw [← repr_padicEvalTensor, ← repr_padicEvalTensor, h v]

/-- A family of `ℓ`-adic tensors lying in the `ℤ_ℓ`-span of the basis lattice at almost every
retained place. -/
def PadicEventuallyIntegral (z : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v] ⊗[ℚ] V) :
    Prop :=
  ∀ᶠ v : PrimeToFinitePlace p in cofinite, z v ∈ Algebra.PadicLattice.padicSpan (placePrime p v)
    (TensorProduct.mk ℚ ℚ_[placePrime p v] V 1) (Submodule.span ℤ (Set.range b))

/-- Assemble an eventually integral family of `ℓ`-adic tensors into a prime-to-`p`
finite-adelic tensor. -/
def ofPadic (z : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v] ⊗[ℚ] V)
    (h : PadicEventuallyIntegral p b z) : PrimeToFiniteAdeles p ⊗[ℚ] V :=
  (b.baseChange (PrimeToFiniteAdeles p)).equivFun.symm
    (fun i => ⟨fun v => (placeEquiv p v).symm ((b.baseChange ℚ_[placePrime p v]).repr (z v) i),
      h.mono fun v hv => by
        refine (placeEquiv_mem_range_iff p v _).mp ?_
        rw [AlgEquiv.apply_symm_apply]
        exact (mem_padicSpan_iff b _ _).mp hv i⟩)

@[simp]
theorem padicEvalTensor_ofPadic (z : ∀ v : PrimeToFinitePlace p, ℚ_[placePrime p v] ⊗[ℚ] V)
    (h : PadicEventuallyIntegral p b z) (v : PrimeToFinitePlace p) :
    padicEvalTensor p v (ofPadic p b z h) = z v := by
  apply (b.baseChange ℚ_[placePrime p v]).repr.injective
  apply Finsupp.ext
  intro i
  rw [repr_padicEvalTensor]
  let a : ι → PrimeToFiniteAdeles p := fun j =>
    ⟨fun w => (placeEquiv p w).symm ((b.baseChange ℚ_[placePrime p w]).repr (z w) j),
      h.mono fun w hw => by
        refine (placeEquiv_mem_range_iff p w _).mp ?_
        rw [AlgEquiv.apply_symm_apply]
        exact (mem_padicSpan_iff b _ _).mp hw j⟩
  change padicEval p v ((b.baseChange (PrimeToFiniteAdeles p)).repr
    ((b.baseChange (PrimeToFiniteAdeles p)).equivFun.symm a) i) = _
  simp only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  exact (placeEquiv p v).apply_symm_apply _

/-- The `ℓ`-adic tensors of a prime-to-`p` finite-adelic tensor lie in the `ℤ_ℓ`-spans of the
basis lattice at almost every retained place. -/
theorem padicEventuallyIntegral_padicEvalTensor (x : PrimeToFiniteAdeles p ⊗[ℚ] V) :
    PadicEventuallyIntegral p b (fun v => padicEvalTensor p v x) := by
  have h := eventuallyIntegral_evalTensor p b x
  refine h.mono fun v hv => ?_
  rw [padicEvalTensor_mem_padicSpan_iff]
  intro i
  have := hv i
  rwa [repr_evalTensor] at this

/-! ### Standardness of the away scalar comparison -/

/-- For any prime-to-`p` comparison of rational scalars, the `ℓ`-adic projection of the
rationalized prime-to-`p` profinite integers matches evaluation of prime-to-`p` finite adeles
at the place of `ℓ`. -/
theorem rationalToPadic_rationalEquiv_symm (hp : p ≠ 0)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (v : PrimeToFinitePlace p) (a : PrimeToFiniteAdeles p) :
    PrimeToProfiniteIntegerRing.rationalToPadic (placePrime p v) p (coprime_placePrime p v)
        ((PrimeToRationalProfiniteIntegerAdeleComparison.rationalEquiv hAway).symm a) =
      padicEval p v a := by
  set a' : FiniteAdeles ℚ := (ratFiniteAdelesSplit p hp).symm (0, a)
  have ha : primeToFiniteRestriction p a' = a := by
    rw [← ratFiniteAdelesSplit_apply_snd p hp a']
    simp only [a', ContinuousAlgEquiv.apply_symm_apply]
  rw [← ha, PrimeToRationalProfiniteIntegerAdeleComparison.rationalEquiv_symm_restrict]
  refine (PrimeToProfiniteIntegerRing.rationalToPadic_restrict (placePrime p v) p
    (coprime_placePrime p v) _).trans ?_
  exact RationalProfiniteIntegerAdeleComparison.rationalEquiv_symm_toPadic h v.1 a'

end Langlands.Global.PrimeToFiniteAdeleCoordinates
