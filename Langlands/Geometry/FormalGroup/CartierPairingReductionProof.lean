import Langlands.Geometry.FormalGroup.CartierPairingReduction

/-! # From the covector comparison to the fraction-valued pairing -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.HomScheme GroupScheme.Cartier.FiniteDual GroupScheme.AffineCoordinates
open FiniteDieudonneRealization
attribute [local instance] coordinateCharP

private lemma onto {R A B E : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
    (hemb : TorsionEmbeddingStatement R) (e : E ≃ₗ[R] (FractionRing R ⧸ LinearMap.range
      (Algebra.linearMap R (FractionRing R))))
    (ht : Module.IsTorsion R A) (ha : IsFiniteLength R A) (hb : IsFiniteLength R B)
    (hle : Module.length R B ≤ Module.length R A)
    (f : (A →ₗ[R] E) →ₗ[R] B) (hf : Function.Injective f) : Function.Surjective f := by
  obtain ⟨ha', _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp ha
  obtain ⟨hb', hb''⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hb
  obtain ⟨g, hg⟩ := hemb A ht
  let e' : (A →ₗ[R] E) ≃ₗ[R] _ := e.congrRight
  rw [← LinearMap.range_eq_top]
  by_contra hn
  apply (Submodule.length_lt hn).not_ge
  apply hle.trans
  apply (Module.length_le_of_injective g hg).trans
  rw [← e'.length_eq, (LinearEquiv.ofInjective f hf).length_eq]

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "W" => WittVector p k
local notation "C" => WittCovector.EventuallyZero p k k
local notation "σ" => WittVector.FractionRing.frobenius p k

private lemma torsion (T : PG) : Module.IsTorsion W ↥(ofGroupScheme p k T.G) := by
  obtain ⟨n, hn⟩ := T.killed
  have h := congrArg (pullbackHom p k (G := T.G) (H := T.G)) hn
  rw [map_nsmul, map_zero, pullbackHom_apply, pullbackCovector_id] at h
  intro x
  have hp : ((p ^ n : ℕ) : W) ≠ 0 := by
    rw [Nat.cast_pow]
    exact pow_ne_zero n (WittVector.p_nonzero p k)
  refine ⟨⟨((p ^ n : ℕ) : W), mem_nonZeroDivisors_of_ne_zero hp⟩, ?_⟩
  change ((p ^ n : ℕ) : W) • x = 0
  rw [Nat.cast_smul_eq_nsmul]
  exact DFunLike.congr_fun h x

private lemma inverse_twist (e : C ≃ₗ[W] TorsionValues p k)
    (he : ∀ a z, e a = fractionClass z →
      e (WittCovector.frobenius p k k a) = fractionClass (σ z))
    (a : C) (z : FractionRing W) (ha : e a = fractionClass z) :
    e ((fieldFrobenius p k).symm a) = fractionClass ((σ).symm z) := by
  rw [← e.apply_symm_apply (fractionClass ((σ).symm z))]
  apply congrArg e
  apply (fieldFrobenius p k).injective
  rw [LinearEquiv.apply_symm_apply, fieldFrobenius_apply]
  apply e.injective
  rw [he _ _ (e.apply_symm_apply _), RingEquiv.apply_symm_apply, ha]

/-- Invert the comparison and postcompose with the perfect field coefficient isomorphism. -/
theorem pairingReduction : PairingReductionStatement p k := by
  intro hemb hfield hlength hinj
  obtain ⟨e, _, he⟩ := hfield
  obtain ⟨b, hb, hop, hnat⟩ := hinj
  let B := fun T : PG => LinearEquiv.ofBijective (b T) ⟨hb T,
    onto hemb e (torsion p k T) (hlength T).1 (hlength T.dual).1 (hlength T).2 (b T) (hb T)⟩
  have inv (T : PG) (u) : (B T).symm (b T u) = u := (B T).symm_apply_apply u
  refine ⟨fun T => (B T).symm.trans e.congrRight, ?_, ?_⟩
  · intro T y x z
    obtain ⟨u, rfl⟩ := (B T).surjective y
    change (_ → e ((B T).symm (frobenius p k (hopfAlgebra T.dual.G.toGrp) (b T u)) x) = _) ∧
      (_ → e ((B T).symm (verschiebung p k (hopfAlgebra T.dual.G.toGrp) (b T u)) x) = _)
    rw [← (hop T u).1, ← (hop T u).2, inv, inv, dualF_apply, dualV_apply]
    constructor
    · intro h
      change e ((B T).symm (B T u) _) = fractionClass z at h
      rw [LinearEquiv.symm_apply_apply] at h
      exact (he _ z h).1
    · intro h
      change e ((B T).symm (B T u) _) = fractionClass z at h
      rw [LinearEquiv.symm_apply_apply] at h
      exact inverse_twist p k e (fun a z ha => (he a z ha).1) _ z h
  · intro T U f y
    obtain ⟨u, rfl⟩ := (B T).surjective y
    apply LinearMap.ext
    intro x
    change e ((B U).symm (pullbackCovector p k (G := U.dual.G) (H := T.dual.G)
      (schemeDualMap f) (b T u)) x) = e ((B T).symm (b T u) (pullbackCovector p k f x))
    rw [← hnat, inv, inv]
    rfl

end Langlands.DieudonneCovectors.CartierDual
end
