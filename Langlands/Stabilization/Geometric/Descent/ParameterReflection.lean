import Langlands.GroupScheme.Reductive.SplitIsomorphismProof
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Set

/-! # Recovering roots on the common torus from a finite ambient action -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme

private theorem shear {X : Type*} [AddCommGroup X] (x y : X) (f : X →ₗ[ℤ] ℤ)
    (s t : X ≃ₗ[ℤ] X) (hx : f x = 2) (hy : f y = 2)
    (hs : ∀ z, s z = z - f z • x) (ht : ∀ z, t z = z - f z • y)
    (hst : IsOfFinOrder (s * t)) (g : X →ₗ[ℤ] ℤ) : g x = g y := by
  let p := s * t
  have hp (z : X) : p z = z + f z • (x - y) := by
    change s (t z) = _
    rw [ht, map_sub, map_smul, hs, hs, hy]
    module
  have hfix : p (x - y) = x - y := by
    rw [hp, map_sub, hx, hy, sub_self, zero_smul, add_zero]
  have hpow (n : ℕ) : (p ^ n) x = x + (n : ℤ) • ((2 : ℤ) • (x - y)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', LinearEquiv.mul_apply, ih, map_add, map_smul, map_smul, hfix, hp, hx]
      simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
      abel
  obtain ⟨n, hn, hn'⟩ := hst.exists_pow_eq_one
  have h := hpow n
  change ((s * t) ^ n) x = _ at h
  rw [hn'] at h
  change x = x + (n : ℤ) • ((2 : ℤ) • (x - y)) at h
  have hz := congrArg g (add_left_cancel (show x + (n : ℤ) • ((2 : ℤ) • (x - y)) = x + 0 by
    rw [add_zero]; exact h.symm))
  simp only [map_zero, map_smul, map_sub, smul_eq_mul] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left
    (Int.natCast_ne_zero.mpr hn.ne'))).resolve_left (by norm_num))

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G H : GroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {j : T.toGrp ⟶ H}
    {W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T)}

/-- All actions on the common character lattice induced by normalizing points belong to `W`. -/
def NormalizerActsIn (i : T.toGrp ⟶ G)
    (W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T)) : Prop :=
  ∀ n σ, IsNormalizingPoint i n σ → characterAut σ ∈ W

/-- The cocharacters form exactly the coroot range of an actual root datum. -/
def HasCorootSet [IsAffineHom G.X.hom] (i : T.toGrp ⟶ G) (C : Set (cocharacterLattice T)) : Prop :=
  ∃ (J : Type) (P : RootDatum J (characterLattice T) (cocharacterLattice T)),
    IsRootDatumOf i P ∧ Set.range P.coroot = C

namespace NormalizerActsIn

theorem weyl (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] : NormalizerActsIn i (weylImage i) := by
  intro n σ hn
  let p : normalizerPoints i := ⟨n, σ, hn⟩
  refine ⟨p, ?_⟩
  ext χ
  exact weylAction_eq i (n := p) (σ := σ) hn χ

variable [Finite W] [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {U V : Type} {P : RootDatum U (characterLattice T) (cocharacterLattice T)}
    {Q : RootDatum V (characterLattice T) (cocharacterLattice T)}

/-- Equal coroots give equal roots even between different groups, provided
 the two normalizers act through one finite group on the character lattice. -/
theorem root_eq (hi : NormalizerActsIn i W) (hj : NormalizerActsIn j W)
    (hP : IsRootDatumOf i P) (hQ : IsRootDatumOf j Q) {a : U} {b : V}
    (he : P.coroot a = Q.coroot b) : P.root a = Q.root b := by
  obtain ⟨n, σ, hn, hσ⟩ := hP.2.2 a
  obtain ⟨m, τ, hm, hτ⟩ := hQ.2.2 b
  have ho : IsOfFinOrder (P.reflection a * Q.reflection b) := by
    let u : W := ⟨characterAut σ, hi n σ hn⟩
    let v : W := ⟨characterAut τ, hj m τ hm⟩
    have h := W.subtype.isOfFinOrder (isOfFinOrder_of_finite (u * v))
    change IsOfFinOrder (characterAut σ * characterAut τ) at h
    rwa [hσ, hτ] at h
  let f := (latticePairing T).flip (P.coroot a)
  have ha : f (P.root a) = 2 := by
    change latticePairing T (P.root a) (P.coroot a) = 2
    rw [← hP.1]
    exact P.root_coroot_two a
  have hb : f (Q.root b) = 2 := by
    change latticePairing T (Q.root b) (P.coroot a) = 2
    rw [he, ← hQ.1]
    exact Q.root_coroot_two b
  apply P.toPerfPair.injective
  ext ν
  exact shear _ _ f (P.reflection a) (Q.reflection b) ha hb
    (fun χ => by
      rw [RootPairing.reflection_apply]
      change χ - P.toLinearMap χ (P.coroot a) • P.root a = _
      rw [hP.1]; rfl)
    (fun χ => by
      rw [RootPairing.reflection_apply]
      change χ - Q.toLinearMap χ (Q.coroot b) • Q.root b = _
      rw [hQ.1, ← he]; rfl) ho (P.toLinearMap.flip ν)

/-- Split isomorphism with the given identification on the common torus.
 The common finite action removes the ambiguity in passing from coroots to roots. -/
theorem iso (hi : NormalizerActsIn i W) (hj : NormalizerActsIn j W)
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (hs : IsSplitTorus T.toGrp) (hti : IsMaximalTorus i) (htj : IsMaximalTorus j)
    {C : Set (cocharacterLattice T)} (hp : HasCorootSet i C) (hq : HasCorootSet j C) :
    ∃ ψ : G ≅ H, i ≫ ψ.hom = j := by
  obtain ⟨U, P, hP, hp⟩ := hp
  obtain ⟨V, Q, hQ, hq⟩ := hq
  let e := (Equiv.ofInjective P.coroot P.coroot.injective).trans
    ((Set.equivOfEq (hp.trans hq.symm)).trans (Equiv.ofInjective Q.coroot Q.coroot.injective).symm)
  have he (a : U) : Q.coroot (e a) = P.coroot a := by
    change Q.coroot ((Equiv.ofInjective Q.coroot Q.coroot.injective).symm _) = _
    exact congrArg Subtype.val ((Equiv.ofInjective Q.coroot Q.coroot.injective).apply_symm_apply _)
  exact splitCommonTorusIsomorphism k G H hG hH T hs i j hti htj U V P Q hP hQ e
    (funext fun a => hj.root_eq hi hQ hP (he a)) (funext he)

end NormalizerActsIn

end Langlands.Stabilization.Geometric.Descent.Parameter
