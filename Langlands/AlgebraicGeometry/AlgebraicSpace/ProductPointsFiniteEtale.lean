import Langlands.AlgebraicGeometry.AlgebraicSpace.ProductPointsDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.UnramifiedHenselExtension
import Mathlib.RingTheory.Etale.Pi
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Unramified.Finite

/-!
# Finite étale algebras in the proof of Proposition 5.2

The algebra behind the finite étale cover in Conrad's proof of Proposition 5.2 (printed
pp.13–14).

* `etale_adjoinRoot`: for a monic separable polynomial `f` over a commutative ring `R`, the
  algebra `R[X]/(f)` is étale.
* `separable_of_reduction`: a monic polynomial over a local ring whose reduction is
  irreducible and separable is separable.
* `etale_pi`: for étale algebras `A i → B i`, each free with a basis indexed by `Fin d`,
  the product `∏ B i` is étale over `∏ A i`.
-/

noncomputable section

universe u

open Polynomial TensorProduct Module

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

namespace ProductPointsFiniteEtale

section AdjoinRoot

variable {R : Type*} [CommRing R]

/-- For a monic separable polynomial `f`, the algebra `R[X]/(f)` is étale over `R`: it is
the standard étale algebra of the pair `(f, 1)`. -/
theorem etale_adjoinRoot (f : R[X]) (hf : f.Monic) (hs : f.Separable) :
    Algebra.Etale R (AdjoinRoot f) := by
  obtain ⟨a, b, hab⟩ := hs
  let P : StandardEtalePair R := ⟨f, hf, 1, b, a, 0, by rw [pow_zero, ← hab]; ring⟩
  have hroot : P.HasMap (AdjoinRoot.root f) :=
    ⟨by change aeval (AdjoinRoot.root f) f = 0; rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self],
      by change IsUnit (aeval (AdjoinRoot.root f) (1 : R[X])); rw [map_one]; exact isUnit_one⟩
  let φ : P.Ring →ₐ[R] AdjoinRoot f := P.lift (AdjoinRoot.root f) hroot
  have hX : f.eval₂ (Algebra.ofId R P.Ring : R →+* P.Ring) P.X = 0 := P.hasMap_X.1
  let ψ : AdjoinRoot f →ₐ[R] P.Ring := AdjoinRoot.liftAlgHom f (Algebra.ofId R P.Ring) P.X hX
  have hψ : ψ (AdjoinRoot.root f) = P.X := AdjoinRoot.lift_root hX
  have h1 : ψ.comp φ = AlgHom.id R P.Ring := StandardEtalePair.hom_ext (by
    rw [AlgHom.comp_apply, StandardEtalePair.lift_X, hψ, AlgHom.id_apply])
  have h2 : φ.comp ψ = AlgHom.id R (AdjoinRoot f) := AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, hψ, StandardEtalePair.lift_X, AlgHom.id_apply])
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom φ ψ h2 h1)

end AdjoinRoot

section Local

variable {O : Type u} [CommRing O] [IsLocalRing O] (m : O[X])
  [hirr : Fact (Irreducible (UnramifiedHensel.reduction m))]

include hirr in
/-- A monic polynomial over a local ring whose reduction modulo the maximal ideal is
irreducible and separable is separable: its derivative is a unit in the local ring
`O[X]/(m)`, because it is nonzero in the residue field `κ[X]/(m̄)`. -/
theorem separable_of_reduction (hm : m.Monic)
    (hs : (UnramifiedHensel.reduction m).Separable) : m.Separable := by
  let := UnramifiedHensel.isLocalRing m hm
  have h0 : (UnramifiedHensel.reduction m).eval₂
      (AdjoinRoot.of (UnramifiedHensel.reduction m))
      (AdjoinRoot.root (UnramifiedHensel.reduction m)) = 0 := AdjoinRoot.eval₂_root _
  let φ : AdjoinRoot m →+* AdjoinRoot (UnramifiedHensel.reduction m) :=
    AdjoinRoot.lift ((AdjoinRoot.of _).comp (IsLocalRing.residue O)) (AdjoinRoot.root _) (by
      rw [← Polynomial.eval₂_map]
      exact h0)
  have hφ : ∀ g : O[X], φ (AdjoinRoot.mk m g) =
      AdjoinRoot.mk _ (g.map (IsLocalRing.residue O)) := by
    intro g
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def]
    rfl
  have hne : φ (AdjoinRoot.mk m (derivative m)) ≠ 0 := by
    rw [hφ, ← derivative_map, Ne, AdjoinRoot.mk_eq_zero]
    intro hdvd
    exact hirr.out.not_isUnit (hs.isUnit_of_dvd' dvd_rfl hdvd)
  have hle : Ideal.map (algebraMap O (AdjoinRoot m)) (IsLocalRing.maximalIdeal O) ≤
      RingHom.ker φ := by
    rw [Ideal.map_le_iff_le_comap]
    intro c hc
    rw [Ideal.mem_comap, RingHom.mem_ker, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of,
      RingHom.comp_apply, (IsLocalRing.residue_eq_zero_iff c).mpr hc, map_zero]
  have hunit : IsUnit (AdjoinRoot.mk m (derivative m)) := by
    by_contra h
    have hmem : AdjoinRoot.mk m (derivative m) ∈ IsLocalRing.maximalIdeal (AdjoinRoot m) :=
      (IsLocalRing.mem_maximalIdeal _).mpr h
    rw [← IsLocalRing.eq_maximalIdeal (UnramifiedHensel.isMaximal_map m)] at hmem
    exact hne (hle hmem)
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hunit
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [← map_mul, ← map_one (AdjoinRoot.mk m), AdjoinRoot.mk_eq_mk] at hy
  obtain ⟨q, hq⟩ := hy
  exact ⟨-q, g, by linear_combination hq⟩

end Local

section Pi

variable {ι : Type u} {A B : ι → Type u} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
  [∀ i, Algebra (A i) (B i)] {d : ℕ}

open ProductPointsDescent

/-- Multiplication on the tensor square of a product is computed on the factors. -/
theorem lmul'_comparison (t : (∀ i, B i) ⊗[∀ i, A i] (∀ i, B i)) (i : ι) :
    Algebra.TensorProduct.lmul' (∀ i, A i) t i =
      Algebra.TensorProduct.lmul' (A i) (comparison A B t i) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    rw [comparison_tmul, Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.lmul'_apply_tmul]
    rfl
  | add s t hs ht => rw [map_add, map_add, Pi.add_apply, Pi.add_apply, map_add, hs, ht]

/-- A product of unramified finite free algebras of uniform rank is unramified over the
product of the base rings. -/
theorem formallyUnramified_pi (b : ∀ i, Basis (Fin d) (A i) (B i))
    [∀ i, Algebra.FormallyUnramified (A i) (B i)] :
    Algebra.FormallyUnramified (∀ i, A i) (∀ i, B i) := by
  have : Module.Finite (∀ i, A i) (∀ i, B i) := Module.Finite.of_basis (piBasis b)
  have : ∀ i, Module.Finite (A i) (B i) := fun i => Module.Finite.of_basis (b i)
  rw [Algebra.FormallyUnramified.iff_exists_tensorProduct]
  choose t ht₁ ht₂ using fun i =>
    (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := A i) (S := B i)).mp inferInstance
  obtain ⟨T, hT⟩ := (comparison_bijective b).2 (fun i => t i)
  refine ⟨T, fun s => ?_, ?_⟩
  · apply (comparison_bijective b).1
    rw [map_mul, map_sub, map_zero, hT]
    funext i
    change (comparison A B (1 ⊗ₜ s) i - comparison A B (s ⊗ₜ 1) i) * t i = 0
    rw [comparison_tmul, comparison_tmul]
    exact ht₁ i (s i)
  · funext i
    rw [lmul'_comparison, hT]
    exact ht₂ i

/-- **A product of finite étale algebras of uniform rank is finite étale.** For étale
algebras `A i → B i`, each free with a basis indexed by `Fin d`, the product `∏ B i` is
étale over `∏ A i`. -/
theorem etale_pi (b : ∀ i, Basis (Fin d) (A i) (B i)) [∀ i, Algebra.Etale (A i) (B i)] :
    Algebra.Etale (∀ i, A i) (∀ i, B i) := by
  have := formallyUnramified_pi b
  have : Module.Free (∀ i, A i) (∀ i, B i) := Module.Free.of_basis (piBasis b)
  have : Module.Finite (∀ i, A i) (∀ i, B i) := Module.Finite.of_basis (piBasis b)
  have : Module.FinitePresentation (∀ i, A i) (∀ i, B i) :=
    Module.finitePresentation_of_projective _ _
  exact Algebra.Etale.of_formallyUnramified_of_flat

end Pi

end ProductPointsFiniteEtale

end Langlands.AlgebraicGeometry.AlgebraicSpace
