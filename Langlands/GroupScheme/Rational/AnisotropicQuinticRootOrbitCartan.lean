import Langlands.LinearAlgebra.QuinticRootOrbitCartan
import Langlands.GroupScheme.Absolute.CocharacterDescentLattice
import Langlands.GroupScheme.Rational.AnisotropicSplitTorusHom
import Langlands.GroupScheme.Reductive.RootDatumGaloisCoroots
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Cartan chains in the quintic orbits of an anisotropic torus -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme

local instance quinticRootOrbitAffine {F L : Type u} [Field F] [Field L] [Algebra F L]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F L)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F L))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The coroots in a quintic Galois orbit of a reduced symmetric root datum have zero sum
for an anisotropic torus. In one of the two cyclic orders the first four roots have
Cartan matrix `A₄`. -/
theorem IsRootDatumOf.exists_quinticRootOrbit_cartanA4
    (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (hL : Module.finrank F L = 5)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom]
    (i : T.toGrp ⟶ G)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp)
    (hA : IsAnisotropic T.toGrp)
    (hi : IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F L)).map i).hom.hom.left)
    {J : Type v} [Finite J]
    {P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))}
    [P.IsReduced]
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P)
    (hsym : ∀ a b, P.pairing a b = P.pairing b a)
    (σ : L ≃ₐ[F] L) (hσ : orderOf σ = 5) (a : J) :
    let r (t : ZMod 5) := hP.galoisRootIndexEquiv F L i (σ ^ t.val) a
    (∑ t : ZMod 5, P.coroot (r t)) = 0 ∧
      ∃ s : ZMod 5, (s = 1 ∨ s = 2) ∧
        ∀ x y : Fin 4, P.pairing (r (s * (x.val : ZMod 5))) (r (s * (y.val : ZMod 5))) =
          CartanMatrix.A 4 x y := by
  let r (t : ZMod 5) := hP.galoisRootIndexEquiv F L i (σ ^ t.val) a
  let R := hP.galoisRootDatumActionOfClosedSplitTorus F L i hT hi
  let S := hP.galoisRootIndexAction F L i
  have hr (t : ZMod 5) : (R σ).indexEquiv (r t) = r (t + 1) := by
    have hp₀ : σ ^ ((t.val + 1) % 5) = σ ^ (t.val + 1) := by
      simpa only [hσ] using pow_mod_orderOf σ (t.val + 1)
    have hp : σ ^ (t + 1).val = σ * σ ^ t.val := by
      rw [ZMod.val_add, ZMod.val_one'' (by decide : 5 ≠ 1), hp₀, pow_succ']
    change S σ (S (σ ^ t.val) a) = S (σ ^ (t + 1).val) a
    rw [hp, map_mul]
    rfl
  let : Fintype (L ≃ₐ[F] L) := Fintype.ofFinite _
  let f (t : ZMod 5) : L ≃ₐ[F] L := σ ^ t.val
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_, ?_⟩
    · intro t s he
      apply ZMod.val_injective 5
      apply pow_injOn_Iio_orderOf (x := σ) _ _ he
      · rw [Set.mem_Iio, hσ]
        exact ZMod.val_lt t
      · rw [Set.mem_Iio, hσ]
        exact ZMod.val_lt s
    · rw [ZMod.card, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hL]
  let e := Equiv.ofBijective f hf
  let : Mono ((GroupScheme.baseChange (algebraBaseMap F L)).map i).hom.hom.left := by
    let := hi
    infer_instance
  let : LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap F L)).obj G).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F L))
    infer_instance
  let : Finite (weylImage (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap F L)).map i)) :=
    splitTorusWeylImageFinite L _ _ hT _ hi
  have hzero : (∑ t : ZMod 5, P.coroot (r t)) = 0 := by
    calc
      _ = CocharacterAveraging.galoisOrbitSum F L T (P.coroot a) := by
        apply Fintype.sum_equiv e
        intro t
        exact hP.galoisRootIndexEquiv_coroot F L i (σ ^ t.val) a
      _ = 0 := by
        let ν := CocharacterAveraging.descendedOrbitSum F L T (P.coroot a)
        have hz : CommGroupScheme.groupHom ν = 0 :=
          hA.hom_eq_zero_of_isSplitTorus isSplitTorus_gm (CommGroupScheme.groupHom ν)
        have hv : ν = 0 := congrArg Additive.ofMul hz
        rw [← CocharacterAveraging.baseChange_descendedOrbitSum]
        change cocharacterLattice.baseChange (algebraBaseMap F L) T ν = 0
        rw [hv, map_zero]
  let : Module.Free ℤ (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  exact ⟨hzero, Langlands.LinearAlgebra.quinticRootOrbit_cartanA4 P hsym (R σ) r hr hzero⟩

/-- Coroot sums vanish in quintic Galois orbits of anisotropic tori, and a suitable cyclic
order displays an `A₄` Cartan chain in each orbit of a reduced symmetric root datum. -/
def AnisotropicQuinticRootOrbitCartanStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L],
    Module.finrank F L = 5 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom T.X.hom] (i : T.toGrp ⟶ G),
      IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T).toGrp →
      IsAnisotropic T.toGrp →
      IsClosedImmersion ((GroupScheme.baseChange (algebraBaseMap F L)).map i).hom.hom.left →
      ∀ (J : Type v) [Finite J]
        (P : RootDatum J
          (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T))
          (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)))
        [P.IsReduced]
        (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
          ((GroupScheme.baseChange (algebraBaseMap F L)).map i) P),
        (∀ a b, P.pairing a b = P.pairing b a) →
        ∀ (σ : L ≃ₐ[F] L), orderOf σ = 5 →
          ∀ a : J,
            let r (t : ZMod 5) := hP.galoisRootIndexEquiv F L i (σ ^ t.val) a
            (∑ t : ZMod 5, P.coroot (r t)) = 0 ∧
              ∃ s : ZMod 5, (s = 1 ∨ s = 2) ∧
                ∀ x y : Fin 4,
                  P.pairing (r (s * (x.val : ZMod 5))) (r (s * (y.val : ZMod 5))) =
                    CartanMatrix.A 4 x y

theorem anisotropicQuinticRootOrbitCartan : AnisotropicQuinticRootOrbitCartanStatement.{u, v} := by
  intro F L _ _ _ _ _ hL G _ _ T _ i hT hA hi J _ P _ hP hsym σ hσ a
  exact hP.exists_quinticRootOrbit_cartanA4 F L hL i hT hA hi hsym σ hσ a

end Langlands.GroupScheme
