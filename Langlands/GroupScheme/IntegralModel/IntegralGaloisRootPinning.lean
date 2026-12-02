import Langlands.GroupScheme.IntegralModel.IntegralLineRescaling
import Langlands.GroupScheme.IntegralModel.LieLattice
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.Lie.WeightLineGaloisCoordinates
import Langlands.GroupScheme.Reductive.RootDatumGaloisSimpleRoots

/-! # Galois-compatible root pinnings by integral generators -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

local instance integralGaloisRootPinningAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Algebra A K]
  [IsFractionRing A K]

/-- A Galois-compatible root pinning can be rescaled, by integral powers of a Galois-fixed
uniformizer, to a Galois-compatible root pinning whose vectors are unit multiples of
prescribed vectors `x a`, provided the integral multiples of each `x a` are exactly its
multiples lying in a Galois-stable integral structure `Λ`. -/
theorem RootPinning.exists_integral_galoisCompatible
    {T : CommGroupScheme (Spec (CommRingCat.of K))} {i : T.toGrp ⟶ G_K}
    {J : Type u} {P : RootDatum J (characterLattice T) (cocharacterLattice T)} {b : P.Base}
    (q : RootPinning i P b)
    (ρ : (K ≃ₐ[k] K) →* Equiv.Perm b.support)
    (hq : ∀ (σ : K ≃ₐ[k] K) (a : b.support),
      Lie.baseChangeGaloisEquiv k K G σ (q.rootVector a) = q.rootVector (ρ σ a))
    (ϖ : A) (hϖ : Irreducible ϖ)
    (hϖk : ∀ σ : K ≃ₐ[k] K, σ (algebraMap A K ϖ) = algebraMap A K ϖ)
    (Λ : Submodule A (GenericLie A G_K))
    (hΛ : ∀ (σ : K ≃ₐ[k] K) (y : GenericLie A G_K), y ∈ Λ →
      (GenericLie.equiv A G_K).symm
        (Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv A G_K y)) ∈ Λ)
    (x : b.support → Additive (lieKernel G_K (CommRingCat.of K)))
    (hxw : ∀ a : b.support, x a ∈ weightSpace i (P.root a)) (hx0 : ∀ a, x a ≠ 0)
    (hxs : ∀ (a : b.support) (c : K),
      (GenericLie.equiv A G_K).symm (c • x a) ∈ Λ ↔ c ∈ Set.range (algebraMap A K)) :
    ∃ (q' : RootPinning i P b) (u : b.support → Aˣ),
      (∀ a : b.support, q'.rootVector a = algebraMap A K (u a : A) • x a) ∧
      ∀ (σ : K ≃ₐ[k] K) (a : b.support),
        Lie.baseChangeGaloisEquiv k K G σ (q'.rootVector a) = q'.rootVector (ρ σ a) := by
  let e := GenericLie.equiv A G_K
  let π : K := algebraMap A K ϖ
  have hπ0 : π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hϖ.ne_zero
  have hπσ (σ : K ≃ₐ[k] K) (m : ℤ) : σ (π ^ m) = π ^ m := by
    rw [map_zpow₀, hϖk σ]
  -- each pinned vector is a nonzero multiple of the prescribed vector
  have hdata : ∀ a : b.support, ∃ (n : ℤ) (u : Aˣ),
      π ^ (-n) • e.symm (q.rootVector a) = (u : A) • e.symm (x a) ∧
        ∀ m : ℤ, (π ^ (-m) • e.symm (q.rootVector a) ∈ Λ ↔ m ≤ n) := by
    intro a
    have hW : Module.finrank K (weightSpace i (P.root a)) = 1 := by
      have h := (q.trivialization a).finrank_eq
      simpa using h.symm
    obtain ⟨d, hd, hv⟩ := IntegralModel.IntegralLineRescaling.exists_smul_eq_of_finrank_eq_one hW
      (hxw a) (hx0 a) (q.rootVector_mem a) (q.rootVector_ne_zero a)
    refine IntegralModel.IntegralLineRescaling.exists_zpow_smul_eq (Λ := Λ) hϖ (x := e.symm (x a))
      (fun c => ?_) hd (by rw [hv, LinearEquiv.map_smul])
    rw [← LinearEquiv.map_smul]
    exact hxs a c
  choose n u hnu hpat using hdata
  -- the exponents are constant on Galois orbits
  have hn : ∀ (σ : K ≃ₐ[k] K) (a : b.support), n (ρ σ a) = n a := by
    intro σ a
    apply IntegralModel.IntegralLineRescaling.eq_of_forall_le_iff
    intro m
    rw [← hpat, ← hpat, ← hq σ a]
    have hmove : e.symm (π ^ (-m) • Lie.baseChangeGaloisEquiv k K G σ (q.rootVector a)) =
        e.symm (Lie.baseChangeGaloisEquiv k K G σ (e (π ^ (-m) • e.symm (q.rootVector a)))) := by
      congr 1
      rw [LinearEquiv.map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.map_smulₛₗ]
      change _ = σ (π ^ (-m)) • _
      rw [hπσ]
    rw [← LinearEquiv.map_smul, hmove]
    constructor
    · intro h
      have h' := hΛ σ⁻¹ _ h
      rw [LinearEquiv.apply_symm_apply, ← Lie.baseChangeGaloisEquiv_mul, inv_mul_cancel,
        Lie.baseChangeGaloisEquiv_one, LinearEquiv.symm_apply_apply] at h'
      exact h'
    · intro h
      exact hΛ σ _ h
  -- the rescaled root pinning
  let c : b.support → Kˣ := fun a => Units.mk0 (π ^ (-n a)) (zpow_ne_zero _ hπ0)
  let q' : RootPinning i P b :=
    { trivialization := fun a => (LinearEquiv.smulOfUnit (c a)).trans (q.trivialization a) }
  have hq' : ∀ a, q'.rootVector a = π ^ (-n a) • q.rootVector a := by
    intro a
    change (q.trivialization a ((c a : K) • (1 : K))).val = _
    rw [q.trivialization_apply_val, smul_eq_mul, mul_one]
    rfl
  refine ⟨q', u, fun a => ?_, fun σ a => ?_⟩
  · rw [hq']
    apply e.symm.injective
    rw [LinearEquiv.map_smul, hnu a, LinearEquiv.map_smul, algebraMap_smul]
  · rw [hq', hq', LinearEquiv.map_smulₛₗ, hq σ a, hn σ a]
    change σ (π ^ (-n a)) • _ = _
    rw [hπσ]

/-- Let `e` be an involution of the roots of an integral root datum negating every root. If the
positive roots of a base `c` are the images under `e` of the positive roots of a base `b`,
then the simple roots of `c` are the images under `e` of the simple roots of `b`. -/
theorem RootDatum.mem_support_iff_of_neg {J₀ : Type*} {M N : Type u} [Finite J₀] [AddCommGroup M]
    [AddCommGroup N] (P : RootDatum J₀ M N) (b c : P.Base) (e : J₀ → J₀)
    (he : ∀ j, P.root (e j) = -P.root j) (hinv : ∀ j, e (e j) = j)
    (hpos : ∀ j, c.IsPos (e j) ↔ b.IsPos j) (i : J₀) :
    e i ∈ c.support ↔ i ∈ b.support := by
  rw [RootPairing.Base.mem_support_iff_positive_indecomposable P c,
    RootPairing.Base.mem_support_iff_positive_indecomposable P b, hpos]
  constructor
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun j l hj hl heq => h (e j) (e l) ((hpos j).mpr hj) ((hpos l).mpr hl) ?_⟩
    rw [he, he, he, heq, neg_add]
  · rintro ⟨hi, h⟩
    refine ⟨hi, fun j l hj hl heq => h (e j) (e l) ?_ ?_ ?_⟩
    · rw [← hpos, hinv]
      exact hj
    · rw [← hpos, hinv]
      exact hl
    · rw [he, he]
      have h2 := congrArg Neg.neg heq
      rw [← he, hinv, neg_add] at h2
      exact h2

end Langlands.GroupScheme
