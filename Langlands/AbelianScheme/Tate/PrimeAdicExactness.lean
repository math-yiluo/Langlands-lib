import Langlands.AbelianScheme.Tate.PrimeAdic
import Langlands.AbelianScheme.Tate.MultiplicativePrime
import Langlands.AbelianScheme.Tate.TwistRankProof
import Mathlib.RingTheory.Flat.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Left exactness and rank bounds for prime-adic Tate modules

The integral prime-adic Tate module is left exact on group-scheme kernels, and the rational
Tate module is controlled by the integral one through the flat scalar extension
`ℤ_[p] → ℚ_[p]`. Together with the rank-one Tate module of `𝔾_m` over a separably closed
field, these give dimension bounds for rational Tate modules. -/

set_option maxHeartbeats 800000

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.Tate.PrimeAdic

universe u v w

section LinearAlgebra

variable {R : Type w} {K : Type w} [CommRing R] [Field K] [Algebra R K] [Module.Flat R K]

/-- Base change along a flat field extension bounds the middle term of a sequence exact in
the middle by the sum of the outer terms. -/
theorem finiteDimensional_baseChange_of_exact
    {L M N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {f : L →ₗ[R] M} {g : M →ₗ[R] N} (h : Function.Exact f g)
    [FiniteDimensional K (K ⊗[R] L)] [FiniteDimensional K (K ⊗[R] N)] :
    FiniteDimensional K (K ⊗[R] M) ∧
      Module.finrank K (K ⊗[R] M) ≤
        Module.finrank K (K ⊗[R] L) + Module.finrank K (K ⊗[R] N) := by
  have hex : Function.Exact (f.baseChange K) (g.baseChange K) :=
    Module.Flat.lTensor_exact K h
  have hker : LinearMap.ker (g.baseChange K) = LinearMap.range (f.baseChange K) :=
    hex.linearMap_ker_eq
  have hfin : FiniteDimensional K (K ⊗[R] M) := by
    have h1 := (g.baseChange K).rank_range_add_rank_ker
    rw [hker] at h1
    change Module.Finite K (K ⊗[R] M)
    rw [← Module.rank_lt_aleph0_iff, ← h1]
    exact Cardinal.add_lt_aleph0 (Module.rank_lt_aleph0 _ _) (Module.rank_lt_aleph0 _ _)
  refine ⟨hfin, ?_⟩
  have h2 := (g.baseChange K).finrank_range_add_finrank_ker
  rw [hker] at h2
  rw [← h2, add_comm]
  exact add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)

/-- Base change along a flat field extension preserves an injection into a module whose base
change is finite dimensional, and bounds the dimension. -/
theorem finiteDimensional_baseChange_of_injective
    {M : Type*} {N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {g : M →ₗ[R] N} (hg : Function.Injective g) [FiniteDimensional K (K ⊗[R] N)] :
    FiniteDimensional K (K ⊗[R] M) ∧
      Module.finrank K (K ⊗[R] M) ≤ Module.finrank K (K ⊗[R] N) := by
  have hinj : Function.Injective (g.baseChange K) :=
    Module.Flat.lTensor_preserves_injective_linearMap g hg
  have : FiniteDimensional K (K ⊗[R] M) := FiniteDimensional.of_injective _ hinj
  exact ⟨this, LinearMap.finrank_le_finrank_of_injective hinj⟩

end LinearAlgebra

variable (p : ℕ) [Fact p.Prime]

/-- The field `ℚ_[p]` is flat over `ℤ_[p]`, being its field of fractions. -/
theorem padic_flat : Module.Flat ℤ_[p] ℚ_[p] :=
  IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p])

/-- The rational Tate module of a finite free family has dimension the size of the family. -/
theorem finrank_baseChange_pi (I : Type*) [Finite I] :
    FiniteDimensional ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (I → ℤ_[p])) ∧
      Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] (I → ℤ_[p])) = Nat.card I := by
  have := Fintype.ofFinite I
  refine ⟨inferInstance, ?_⟩
  rw [Module.finrank_baseChange, Module.finrank_pi, Nat.card_eq_fintype_card]

section Kernel

variable {S : Scheme.{u}} {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]
  (T : Over S)

/-- The integral prime-adic Tate module is left exact: the Tate module of the kernel of a
homomorphism is the kernel of the induced map on Tate modules. -/
theorem map_kernelι_exact (f : G ⟶ H) :
    Function.Exact (map T p (kernelι f)) (map T p f) := by
  intro y
  constructor
  · intro hy
    have hs : ∀ n, (Additive.toMul (y.val n)).val ≫ f.hom.hom = 1 := fun n =>
      congrArg (fun z : Integral H T p => (Additive.toMul (z.val n)).val) hy
    let a : ∀ n, ((yonedaGrp.map f).app (.op T)).hom.ker := fun n => ⟨_, hs n⟩
    let t : ∀ n, T ⟶ (kernel f).X := fun n => (kernelPointsEquiv f T).symm (a n)
    have ht : ∀ n, t n ≫ (kernelι f).hom.hom = (Additive.toMul (y.val n)).val := fun n =>
      congrArg Subtype.val ((kernelPointsEquiv f T).apply_symm_apply (a n))
    have hpow : ∀ n (m : ℕ),
        (t n ^ m) ≫ (kernelι f).hom.hom = (Additive.toMul (y.val n)).val ^ m :=
      fun n m => by rw [MonObj.pow_comp, ht]
    have hmem : ∀ n, t n ∈ levelGroup (kernel f) T (p ^ n) := fun n => by
      rw [mem_levelGroup]
      apply (cancel_mono (kernelι f).hom.hom).mp
      rw [hpow, MonObj.one_comp]
      exact (mem_levelGroup G T (p ^ n) _).mp (Additive.toMul (y.val n)).property
    let x : Integral (kernel f) T p := ⟨fun n => Additive.ofMul ⟨t n, hmem n⟩, by
      intro n
      apply toSection_injective (kernel f) T (p ^ n)
      change t (n + 1) ^ (p ^ (n + 1) / p ^ n) = t n
      apply (cancel_mono (kernelι f).hom.hom).mp
      rw [hpow, ht]
      exact congrArg (fun z => (Additive.toMul z).val) (y.property n)⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    funext n
    apply toSection_injective G T (p ^ n)
    exact ht n
  · rintro ⟨x, rfl⟩
    apply Subtype.ext
    funext n
    apply toSection_injective H T (p ^ n)
    change ((Additive.toMul (x.val n)).val ≫ (kernelι f).hom.hom) ≫ f.hom.hom = 1
    rw [Category.assoc]
    have hx := (kernelPointsEquiv f T (Additive.toMul (x.val n)).val).property
    exact hx

end Kernel

section Family

variable {S : Scheme.{u}} {G : Grp (Over S)} [IsCommMonObj G.X] (T : Over S)

/-- A family of homomorphisms that is jointly injective on prime-power torsion points induces
an injective map of integral Tate modules. -/
theorem map_pi_injective {I : Type*} {H : I → Grp (Over S)} [∀ i, IsCommMonObj (H i).X]
    (f : ∀ i, G ⟶ H i)
    (hf : ∀ (n : ℕ) (s : T ⟶ G.X), s ^ (p ^ n) = 1 → (∀ i, s ≫ (f i).hom.hom = 1) → s = 1) :
    Function.Injective (LinearMap.pi fun i => map T p (f i)) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  apply Subtype.ext
  funext n
  apply toSection_injective G T (p ^ n)
  have h1 := (mem_levelGroup G T (p ^ n) _).mp (Additive.toMul (x.val n)).property
  have h2 : ∀ i, (Additive.toMul (x.val n)).val ≫ (f i).hom.hom = 1 := fun i =>
    congrArg (fun z : Integral (H i) T p => (Additive.toMul (z.val n)).val) (congrFun hx i)
  exact hf n _ h1 h2

end Family

section Multiplicative

/-- Over a separably closed field in which `p` is invertible, the integral prime-adic Tate
module of `𝔾_m` at the base point is free of rank one. -/
theorem nonempty_gm_integralEquiv (k : Type u) [Field k] [IsSepClosed k] (hp : (p : k) ≠ 0) :
    Nonempty (Integral (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) p ≃ₗ[ℤ_[p]]
      ℤ_[p]) := by
  obtain ⟨e⟩ := TateTwist.integralRankOne k p inferInstance hp
  exact ⟨(Gm.TateComparison.primeIntegralEquiv _ p).trans
    ((TateTwist.mapEquiv p
      (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv).trans e.symm)⟩

end Multiplicative

end Langlands.GroupScheme.Tate.PrimeAdic
