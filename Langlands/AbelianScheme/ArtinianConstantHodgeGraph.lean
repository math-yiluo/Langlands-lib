import Langlands.AbelianScheme.ArtinianMarkedHodgeClassification
import Langlands.AbelianScheme.ArtinianMarkedHodgeScalar
import Langlands.LinearAlgebra.SquareZeroTensorGraph
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Graph coordinates for the Hodge step on a constant abelian scheme -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.LinearAlgebra
open scoped TensorProduct CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [Algebra ℚ k]
  (A : AbelianScheme (Spec (CommRingCat.of k))) (U : Scheme.AffineOpenCover.{u} A.X.left)
  [Finite U.I₀] (β : U.I₀ → U.I₀)
  (hβ : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  {Q : Submodule k (H1 A.X.hom U)} (hQ : IsCompl (hodgeF1 A.X.hom U) Q)

local notation "F" => hodgeF1 A.X.hom U
local notation "H" => H1 A.X.hom U

section Scalar

variable (R : Type u) [CommRing R] [Algebra k R] [IsLocalRing R] [IsArtinianRing R]

local notation "X" => (R ⊗[k] ↥F) × (R ⊗[k] Q)
local notation "fR" => scalarStructure A.X.hom R
local notation "UR" => scalarAffineCover A.X.hom R U
local notation "HR" => H1 (scalarStructure A.X.hom R) (scalarAffineCover A.X.hom R U)

/-- In the constant lift the two factors are the scalar extensions of the
Hodge step and a chosen complement on the field. -/
def constantHodgeCoordinates : X ≃ₗ[R] HR :=
  (TensorProduct.prodRight k R R F Q).symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl R R) (Submodule.prodEquivOfIsCompl F Q hQ) ≪≫ₗ
    deRhamH1ScalarEquivOfInversionCover A U R β hβ hInv

set_option quotPrecheck false in
local notation "E" => constantHodgeCoordinates A U (R := R) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)

@[simp] theorem constantHodgeCoordinates_tmul (r : R) (p : F) (z : Q) :
    E (r ⊗ₜ[k] p, r ⊗ₜ[k] z) =
      r • scalarPullbackH1 A.X.hom R U ((p : H) + (z : H)) := by
  simp only [constantHodgeCoordinates, LinearEquiv.trans_apply, TensorProduct.prodRight_symm_tmul,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply]
  exact scalarDeRhamH1Map_tmul A.X.hom R U r _

private theorem constantHodgeCoordinates_inl :
    (E).toLinearMap.comp (LinearMap.inl R (R ⊗[k] ↥F) (R ⊗[k] Q)) =
      (scalarDeRhamH1Map A.X.hom R U).comp ((F).subtype.baseChange R) := by
  let : Module k HR := Module.restrictScalars k R HR
  let : IsScalarTower k R HR := IsScalarTower.restrictScalars k R HR
  apply TensorProduct.AlgebraTensorModule.ext
  intro r p
  change E (r ⊗ₜ[k] p, 0) = scalarDeRhamH1Map A.X.hom R U ((F).subtype.baseChange R (r ⊗ₜ[k] p))
  rw [← show r ⊗ₜ[k] (0 : Q) = 0 by simp,
    constantHodgeCoordinates_tmul, LinearMap.baseChange_tmul, scalarDeRhamH1Map_tmul]
  rw [Submodule.coe_zero, add_zero]
  rfl

/-- The first coordinate submodule is precisely the scalar-extended Hodge step. -/
theorem constantHodgeCoordinates_first :
    ((0 : (R ⊗[k] ↥F) →ₗ[R] R ⊗[k] Q).graph).map (E).toLinearMap = hodgeF1 fR UR := by
  have hgraph : (0 : (R ⊗[k] ↥F) →ₗ[R] R ⊗[k] Q).graph =
      LinearMap.range (LinearMap.inl R (R ⊗[k] ↥F) (R ⊗[k] Q)) := by
    ext ⟨p, q⟩
    simp only [LinearMap.mem_graph_iff, LinearMap.zero_apply, LinearMap.mem_range]
    constructor
    · intro h
      exact ⟨p, Prod.ext rfl h.symm⟩
    · rintro ⟨r, hr⟩
      exact (congrArg Prod.snd hr).symm
  rw [hgraph, ← LinearMap.range_comp, constantHodgeCoordinates_inl, LinearMap.range_comp,
    ← Submodule.baseChange, Submodule.baseChange_eq_span, Submodule.map_span]
  have hset :
      (scalarDeRhamH1Map A.X.hom R U) ''
        ((F).map (TensorProduct.mk k R H 1) : Set (R ⊗[k] H)) =
      scalarPullbackH1 A.X.hom R U '' (F : Set H) := by
    rw [Submodule.map_coe, Set.image_image]
    congr 1
    funext x
    exact (scalarDeRhamH1Map_tmul A.X.hom R U (1 : R) x).trans (one_smul _ _)
  rw [hset]
  exact scalarHodgeF1_eq_span (A := A) (T := R) U

end Scalar

private def submoduleLiftEquiv {R Source Target : Type*} [CommRing R]
    [AddCommGroup Source] [Module R Source] [AddCommGroup Target] [Module R Target]
    (J : Ideal R) (e : Source ≃ₗ[R] Target)
    (L : Submodule R Source) (G : Submodule R Target) (hf : L.map e.toLinearMap = G) :
    {N : Submodule R Source // IsComplemented N ∧ N ⊔ J • ⊤ = L ⊔ J • ⊤} ≃
      {N : Submodule R Target // IsComplemented N ∧ N ⊔ J • ⊤ = G ⊔ J • ⊤} := by
  have hj (N : Submodule R Source) : (N ⊔ J • ⊤).map e.toLinearMap = N.map e.toLinearMap ⊔ J • ⊤ := by
    rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
  let eS := Submodule.orderIsoMapComap e
  refine Equiv.subtypeEquiv eS.toEquiv (fun N => ?_)
  change (IsComplemented N ∧ N ⊔ J • ⊤ = L ⊔ J • ⊤) ↔
    (IsComplemented (N.map e.toLinearMap) ∧ N.map e.toLinearMap ⊔ J • ⊤ = G ⊔ J • ⊤)
  have hred : N ⊔ J • ⊤ = L ⊔ J • ⊤ ↔ N.map e.toLinearMap ⊔ J • ⊤ = G ⊔ J • ⊤ := by
    rw [← hf, ← hj, ← hj]
    exact (Submodule.map_injective_of_injective e.injective).eq_iff.symm
  rw [hred]
  refine and_congr_left' ?_
  change IsComplemented N ↔ IsComplemented (eS N)
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨eS K, eS.isCompl hK⟩
  · rintro ⟨K, hK⟩
    refine ⟨eS.symm K, ?_⟩
    have h := eS.symm.isCompl hK
    rwa [eS.symm_apply_apply] at h

section Graph

variable (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
  [IsLocalRing (TrivSqZeroExt k M)] [IsArtinianRing (TrivSqZeroExt k M)]

local notation "Ext" => TrivSqZeroExt k M
local notation "J" => TrivSqZeroExt.kerIdeal k M
set_option quotPrecheck false in
local notation "AR" => (baseChange (scalarBaseMap (R := k) Ext)).obj A
local notation "UR" => scalarAffineCover A.X.hom Ext U
set_option quotPrecheck false in
local notation "E" =>
  constantHodgeCoordinates A U (R := Ext) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)
set_option quotPrecheck false in
local notation "G" => (0 : (Ext ⊗[k] ↥F) →ₗ[Ext] Ext ⊗[k] Q).graph

/-- The constant coordinates transport exactly the complemented lifts with
the prescribed reduction to the split square-zero graph problem. -/
def constantHodgeLiftsEquiv :
    LiftedHodgeSummands (I := J) (B := AR) UR ≃ SquareZeroTensorGraph.Lifts (k := k) M ↥F Q := by
  let F' := hodgeF1 (scalarStructure A.X.hom Ext) UR
  refine submoduleLiftEquiv J (E).symm F' G ?_
  have h : (G).map (E).toLinearMap = F' :=
    constantHodgeCoordinates_first A U (R := Ext) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)
  rw [← h, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

end Graph

end Langlands.AbelianScheme
