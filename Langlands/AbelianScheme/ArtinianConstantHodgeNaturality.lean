import Langlands.AbelianScheme.ArtinianConstantHodgeGraph
import Langlands.AbelianScheme.ArtinianConstantCohomologyComposition
import Langlands.AbelianScheme.ArtinianHodgeGlobalNaturality
import Langlands.LinearAlgebra.SquareZeroGraphAction

/-! # Naturality of the Hodge coordinates on a constant abelian scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.LinearAlgebra
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2300000
set_option quotPrecheck false

namespace Langlands.AbelianScheme

section ReducedPullback

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {I : Ideal k} {J : Ideal R} (hIJ : I ≤ J.comap (algebraMap k R))
  {A B : AbelianScheme (Spec (CommRingCat.of k))}

local notation "s" => scalarBaseMap (R := k) R
local notation "q" => quotientBaseMap I
local notation "q'" => quotientBaseMap J
local notation "μ" => scalarQuotientBaseMap hIJ

private theorem rationalEqToIso_hom_app {S T : Scheme.{u}} {b c : T ⟶ S} (e : b = c)
    (X : AbelianScheme S) :
    (eqToIso (congrArg rationalBaseChange e)).hom.app (Rationalization.of X) =
      homToHom0 (eqToHom (congrArg (fun t => (baseChange t).obj X) e)) := by
  cases e
  rfl

private def rationalSquareIso {S W W' Z : Scheme.{u}} (g : W ⟶ S) (g' : W' ⟶ S)
    (a : Z ⟶ W) (a' : Z ⟶ W') (h : a ≫ g = a' ≫ g') :
    rationalBaseChange g ⋙ rationalBaseChange a ≅ rationalBaseChange g' ⋙ rationalBaseChange a' :=
  (rationalBaseChangeCompNatIso g a).symm ≪≫
    eqToIso (congrArg rationalBaseChange h) ≪≫ rationalBaseChangeCompNatIso g' a'

private theorem rationalSquareIso_app {S W W' Z : Scheme.{u}} (g : W ⟶ S) (g' : W' ⟶ S)
    (a : Z ⟶ W) (a' : Z ⟶ W') (h : a ≫ g = a' ≫ g') (X : AbelianScheme S) :
    (rationalSquareIso g g' a a' h).app (Rationalization.of X) =
      (rationalization Z).mapIso (baseChangeSquareIso g g' a a' h X) := by
  let d := congrArg (fun b => (baseChange b).obj X) h
  have hm : (eqToIso (congrArg rationalBaseChange h)).app (Rationalization.of X) =
      (rationalization Z).mapIso (eqToIso d) := by
    apply Iso.ext
    exact rationalEqToIso_hom_app h X
  have hl : (rationalBaseChangeCompNatIso g a).symm.app (Rationalization.of X) =
      ((rationalization Z).mapIso (baseChangeCompIso g a X)).symm := rfl
  have hr : (rationalBaseChangeCompNatIso g' a').app (Rationalization.of X) =
      (rationalization Z).mapIso (baseChangeCompIso g' a' X) := rfl
  rw [rationalSquareIso, NatIso.trans_app, NatIso.trans_app, hl, hm, hr,
    ← Functor.mapIso_symm, ← Functor.mapIso_trans, ← Functor.mapIso_trans]
  rfl

set_option maxHeartbeats 5600000 in
/-- The comparison of quotient and scalar extension is natural on the
rational homomorphisms lifted from the original base. -/
theorem scalarQuotientHom0_rationalBaseChange (a : Hom0 A B) :
    scalarQuotientHom0 (A := A) (B := B) hIJ (rationalBaseChangeHom q a) =
      rationalBaseChangeHom q' (rationalBaseChangeHom s a) := by
  let F := rationalBaseChange s ⋙ rationalBaseChange q'
  let G := rationalBaseChange q ⋙ rationalBaseChange μ
  let N : F ≅ G := rationalSquareIso s q q' μ (scalarQuotient_comm hIJ)
  let e (X : AbelianScheme (Spec (CommRingCat.of k))) :=
    (rationalization (Spec (CommRingCat.of (R ⧸ J)))).mapIso (scalarQuotientIso hIJ X)
  have he (X : AbelianScheme (Spec (CommRingCat.of k))) : N.hom.app (Rationalization.of X) = (e X).hom := by
    exact congrArg Iso.hom (rationalSquareIso_app s q q' μ (scalarQuotient_comm hIJ) X)
  have hn : F.map a ≫ (e B).hom = (e A).hom ≫ G.map a := by
    simpa only [he A, he B] using N.hom.naturality (X := Rationalization.of A) (Y := Rationalization.of B) a
  have hc : ((e A).hom ≫ G.map a) ≫ (e B).inv = F.map a := by
    rw [← hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [scalarQuotientHom0, LinearMap.comp_apply, LinearMap.flip_apply]
  exact hc

end ReducedPullback

variable {k : Type u} [Field k] [Algebra ℚ k]
  (A : AbelianScheme (Spec (CommRingCat.of k))) (U : Scheme.AffineOpenCover.{u} A.X.left)
  [Finite U.I₀] (β : U.I₀ → U.I₀)
  (hβ : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  {Q : Submodule k (H1 A.X.hom U)} (hQ : IsCompl (hodgeF1 A.X.hom U) Q)

local notation "F" => hodgeF1 A.X.hom U
local notation "coord[" S₁ "]" => constantHodgeCoordinates A U (R := S₁)
  (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)
local notation "first" R => R ⊗[k] ↥F
local notation "second" R => R ⊗[k] ↥Q
local notation "f" R => scalarStructure A.X.hom R
local notation "cover" R => scalarAffineCover A.X.hom R U
local notation "const[" S₁ "]" => (baseChange (scalarBaseMap (R := k) S₁)).obj A

section Scalar

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
  [Algebra R T] [IsScalarTower k R T] [IsLocalRing R] [IsArtinianRing R]
  [IsLocalRing T] [IsArtinianRing T]

local notation "L" => (IsScalarTower.toAlgHom k R T).toLinearMap

/-- Scalar change on the two constant coordinates applies the ring map to
both tensor factors carrying scalars. -/
theorem constantHodgeCoordinates_scalar_comp (x : first R) (y : second R) :
    scalarCompPullbackH1 (R := R) (T := T) A U
        (coord[T] (TensorProduct.map L LinearMap.id x, TensorProduct.map L LinearMap.id y)) =
      scalarPullbackH1 (f R) T (cover R) (coord[R] (x, y)) := by
  let d := TensorProduct.prodRight k R R F Q
  let m : ((first R) × (second R)) →ₗ[k] ((first T) × (second T)) :=
    (TensorProduct.map L LinearMap.id).prodMap (TensorProduct.map L LinearMap.id)
  let a := scalarCompPullbackH1 (R := R) (T := T) A U
  let b := scalarPullbackH1 (f R) T (cover R)
  have h (z : R ⊗[k] (F × Q)) : a (coord[T] (m (d z))) = b (coord[R] (d z)) := by
    induction z using TensorProduct.inductionOn with
    | tmul r p =>
      change a (coord[T] (TensorProduct.map L LinearMap.id (r ⊗ₜ[k] p.1),
        TensorProduct.map L LinearMap.id (r ⊗ₜ[k] p.2))) =
        b (coord[R] (r ⊗ₜ[k] p.1, r ⊗ₜ[k] p.2))
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, constantHodgeCoordinates_tmul,
        map_smul a, LinearMap.map_smulₛₗ b]
      exact congrArg (L r • ·) (scalarCompPullbackH1_apply (R := R) (T := T) A U _)
    | add z w hz hw => simp only [map_add, hz, hw]
  obtain ⟨z, hz⟩ := d.surjective (x, y)
  simpa only [hz, a, b, m, LinearMap.prodMap_apply] using h z

end Scalar

section Action

variable {M : Type u} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [IsLocalRing (TrivSqZeroExt k M)] [IsArtinianRing (TrivSqZeroExt k M)]
  [Algebra ℚ (TrivSqZeroExt k M)] [IsScalarTower ℚ k (TrivSqZeroExt k M)]
  {J : Ideal (TrivSqZeroExt k M)} (hJ : J * J = ⊥)
  (a : Hom0 A A)

local notation "Ext" => TrivSqZeroExt k M
local notation "a₀" => rationalBaseChangeHom (quotientBaseMap J)
  (rationalBaseChangeHom (scalarBaseMap (R := k) Ext) a)
local notation "aH" => liftedHodgeRationalPullback (I := (⊥ : Ideal k)) (Ideal.bot_mul ⊥) U U a

/-- The corrected rational action in constant Hodge coordinates. -/
def constantHodgeAction : Module.End Ext ((first Ext) × (second Ext)) :=
  (coord[Ext]).symm.toLinearMap.comp
    ((deRhamRationalPullback (A := const[Ext]) (B := const[Ext]) hJ (cover Ext) (cover Ext) a₀).comp
      (coord[Ext]).toLinearMap)

private theorem constantHodgeAction_first_tmul (r : Ext) (p : F) :
    constantHodgeAction A U β hβ hInv hQ hJ a (r ⊗ₜ[k] p, 0) = (r ⊗ₜ[k] aH p, 0) := by
  apply (coord[Ext]).injective
  change coord[Ext] ((coord[Ext]).symm
    (deRhamRationalPullback (A := const[Ext]) (B := const[Ext]) hJ (cover Ext) (cover Ext) a₀
      (coord[Ext] (r ⊗ₜ[k] p, 0)))) = _
  rw [LinearEquiv.apply_symm_apply]
  have h (z : F) : coord[Ext] (r ⊗ₜ[k] z, 0) = r • scalarPullbackH1 A.X.hom Ext U z.val := by
    simpa only [TensorProduct.tmul_zero, Submodule.coe_zero, add_zero] using
      constantHodgeCoordinates_tmul A U (R := Ext) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ) r z 0
  rw [h p, h (aH p), map_smul]
  congr 1
  have he := scalarPullbackH1_deRhamRationalPullback (A := A) (B := A)
    (T := Ext) (I := (⊥ : Ideal k)) (J := J) bot_le (Ideal.bot_mul ⊥) hJ U U
    (rationalBaseChangeHom (quotientBaseMap (⊥ : Ideal k)) a) p.val
  rw [scalarQuotientHom0_rationalBaseChange] at he
  exact he.symm

/-- The constant rational endomorphism preserves the first coordinate summand. -/
theorem constantHodgeAction_preserves_first (x : first Ext) :
    (constantHodgeAction A U β hβ hInv hQ hJ a (x, 0)).2 = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul r p => rw [constantHodgeAction_first_tmul]
  | add z w hz hw =>
    rw [show (z + w, (0 : second Ext)) = (z, 0) + (w, 0) by simp, map_add, Prod.snd_add, hz, hw, add_zero]

/-- Reducing the action on the first coordinate gives the field Hodge action. -/
theorem constantHodgeAction_first :
    SquareZeroGraphAction.firstAction (constantHodgeAction A U β hβ hInv hQ hJ a) = aH := by
  apply LinearMap.ext
  intro p
  rw [SquareZeroGraphAction.firstAction, SquareZeroGraphAction.reduceMap_apply]
  change SquareZeroTensorGraph.reduce ((constantHodgeAction A U β hβ hInv hQ hJ a
    ((1 : Ext) ⊗ₜ[k] p, 0)).1) = aH p
  rw [constantHodgeAction_first_tmul]
  simp

end Action

end Langlands.AbelianScheme
