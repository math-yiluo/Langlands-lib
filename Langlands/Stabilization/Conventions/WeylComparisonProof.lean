import Langlands.Stabilization.Conventions.WeylComparison
import Langlands.Stabilization.Conventions.ArchOrbitalProof
import Langlands.Weil.Representation.Semisimplification

/-! # Comparison of Weyl discriminants -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.Weighted Langlands.Stabilization.Geometric

universe u

section
variable {F V : Type u} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Adding a commuting nilpotent endomorphism does not change the characteristic
polynomial. -/
private theorem charpoly_add (n : ℕ) (A N : Module.End F V) (hc : Commute A N)
    (hn : N ^ n = 0) : (A + N).charpoly = A.charpoly := by
  induction n generalizing V with
  | zero =>
    rw [pow_zero] at hn
    have h : N = 0 := by rw [← mul_one N, hn, mul_zero]
    rw [h, add_zero]
  | succ n ih =>
    let K := LinearMap.ker N
    have ha : K ≤ K.comap A := by
      intro x hx
      change A x ∈ LinearMap.ker N
      apply LinearMap.mem_ker.mpr
      change (N * A) x = 0
      rw [← hc.eq, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]
    have hN : K ≤ K.comap N := by
      intro x hx
      change N x ∈ K
      rw [LinearMap.mem_ker.mp hx]
      exact K.zero_mem
    have hsum : K ≤ K.comap (A + N) := by
      intro x hx
      exact K.add_mem (ha hx) (hN hx)
    have hr : (A + N).restrict (p := K) (q := K) hsum = A.restrict (p := K) (q := K) ha := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      change A x + N x = A x
      rw [LinearMap.mem_ker.mp x.property, add_zero]
    have hq : K.mapQ K (A + N) hsum = K.mapQ K A ha + K.mapQ K N hN := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := K.mkQ_surjective y
      exact map_add K.mkQ (A x) (N x)
    have hc' : Commute (K.mapQ K A ha) (K.mapQ K N hN) := by
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := K.mkQ_surjective y
      change K.mkQ ((A * N) x) = K.mkQ ((N * A) x)
      rw [hc.eq]
    have hn' : (K.mapQ K N hN) ^ n = 0 := by
      rw [← K.mapQ_pow hN n]
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := K.mkQ_surjective y
      change K.mkQ ((N ^ n) x) = 0
      apply Submodule.Quotient.mk_eq_zero K |>.mpr
      apply LinearMap.mem_ker.mpr
      change (N * N ^ n) x = 0
      rw [← pow_succ', hn]
      rfl
    rw [FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K (A + N) hsum,
      FiniteRepresentation.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ K A ha,
      hr, hq, ih _ _ hc' hn']

end

theorem weylComparison : WeylComparisonStatement.{u} := by
  intro F _ _ G _ _ hG
  constructor
  · intro x
    have h : adjointDifferential (Iso.refl G) x = adjoint G F (toUnit _ ≫ x) := by
      unfold adjointDifferential adjointAt
      rw [Iso.trans_hom, Iso.refl_hom, Category.id_comp]
      exact LinearMap.ext (Lie.targetMapLinear_innerIso G x F)
    unfold chartDiscriminant
    rw [h]
    rfl
  intro θ hθ s hs
  obtain ⟨he, hd⟩ := ArchOrbital.discriminant hG hθ hs
  refine ⟨he, he, he.symm ▸ hd, ?_⟩
  intro x hx hn
  obtain ⟨n, hn⟩ := hn
  have hc : Commute (adjointDifferential θ s - 1)
      (adjointDifferential θ x - adjointDifferential θ s) :=
    (hx.sub_right (Commute.refl _)).sub_left (Commute.one_left _)
  have hp := charpoly_add n _ _ hc hn
  rw [show adjointDifferential θ s - 1 + (adjointDifferential θ x - adjointDifferential θ s)
    = adjointDifferential θ x - 1 by abel] at hp
  have he' : chartDiscriminant θ x = movingDet (adjointDifferential θ s) :=
    (congrArg Polynomial.trailingCoeff hp).trans he
  refine ⟨he', ?_⟩
  intro _ _ _
  rw [he']
  exact ⟨rfl, rfl⟩

end Langlands.Stabilization.Conventions
