import Langlands.Ngo.ToralTransfer
import Langlands.Ngo.ComplementaryRootsProof
import Langlands.Ngo.ToralQuotientProof
import Mathlib.RingTheory.Adjoin.Tower

/-! # Finiteness and the resultant for split toral transfer

The split invariant-ring calculation of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §§1.9, 1.10.2–3 and 1.11.2, printed pp. 18–22.
-/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

universe u v w z

namespace Langlands.Ngo

/-- Artin–Tate makes the lower subalgebra Noetherian, so every intermediate
subalgebra is a finite module over it. -/
private theorem finite_inclusion_of_finite_ambient {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsNoetherianRing R] {B C : Subalgebra R A} (h : B ≤ C)
    (hA : Algebra.FiniteType R A) (hB : Module.Finite B A) :
    (Subalgebra.inclusion h).Finite := by
  have hfg : B.FG := B.fg_top.mp (fg_of_fg_of_fg R B A hA.out hB.fg_top Subtype.val_injective)
  have : IsNoetherianRing B := isNoetherianRing_of_fg hfg
  let : Algebra B C := (Subalgebra.inclusion h).toRingHom.toAlgebra
  let i : C →ₗ[B] A :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact Module.Finite.of_injective i Subtype.val_injective

/-- Split transfer is finite, factors the toral cover and pulls the ambient
root discriminant back to the subsystem discriminant times the signed square
of the chosen complementary product. -/
theorem toralTransferFinite : ToralTransferStatement.{u, v, w, z} := by
  intro R X _ _ _ _ _ Y _ I J _ _ G H _ _ hGH
  let _ := Fintype.ofFinite I
  let _ := Fintype.ofFinite J
  obtain ⟨hlift, _, hprod⟩ := complementaryRoots I J X Y G H hGH
  have h : toralInvariants R G ≤ toralInvariants R H := by
    intro p hp w
    obtain ⟨v, hv⟩ := hlift w
    have he : toralAction R H w = toralAction R G v := by
      apply toralAlgHom_ext
      intro x
      rw [toralAction_linear, toralAction_linear, hv]
    rw [he]
    exact hp v
  have hfin : (Subalgebra.inclusion h).Finite := by
    let e := SymmetricAlgebra.equivMvPolynomial ((Module.finBasis ℤ X).baseChange R)
    exact finite_inclusion_of_finite_ambient h
      (Algebra.FiniteType.of_surjective e.symm.toAlgHom e.symm.surjective)
      (toralCoverFinite R X I Y G).1
  refine ⟨h, hfin, ?_, ?_, ?_⟩
  · change IsFinite (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h).toRingHom))
    exact (IsFinite.SpecMap_iff _).mpr hfin
  · exact ((algSpec (CommRingCat.of R)).map_comp
      (CommAlgCat.ofHom (toralInvariants R H).val).op
      (CommAlgCat.ofHom (Subalgebra.inclusion h)).op).symm
  · intro S hS
    let f : X →+ toralAlgebra R X :=
      { toFun := toralLinear R
        map_zero' := by simp [toralLinear]
        map_add' := by intro x y; simp [toralLinear, TensorProduct.tmul_add] }
    obtain ⟨hfixed, _, hfull⟩ := hprod S hS _ f
    have hr : toralResultantProduct R S ∈ toralInvariants R H := by
      intro w
      simp only [toralResultantProduct, map_prod, toralAction_linear]
      exact hfixed w
    refine ⟨⟨_, hr⟩, rfl, ?_⟩
    apply Subtype.ext
    change (rootDiscriminant R G).val =
      (rootDiscriminant R H).val * (-1) ^ S.card * toralResultantProduct R S ^ 2
    rw [rootDiscriminant_val, rootDiscriminant_val]
    exact hfull

end Langlands.Ngo
