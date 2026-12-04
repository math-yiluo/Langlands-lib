import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.GroupScheme.AffinePointTopology
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The topology of the actual similitude scheme points -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {R A S : Type u} [CommRing R] [Ring A] [Algebra R A]
  {κ : Type u} [Fintype κ] (b : Module.Basis κ R A) (σ : AlgebraInvolution R A)
  [CommRing S] [Algebra R S] [TopologicalSpace S] [IsTopologicalRing S]

local notation "Sₐ" => CommAlgCat.of (CommRingCat.of R) S
local notation "G" => groupScheme b σ

omit [TopologicalSpace S] [IsTopologicalRing S] in
/-- The affine point comparison with its codomain written as the named carrier `σ.Points S`. -/
private def pointsComparison :
    GroupScheme.affinePoints (groupScheme b σ) Sₐ ≃* AlgebraInvolution.Points σ S :=
  affinePointsEquiv b σ Sₐ

local notation "e" => (pointsComparison b σ :
  GroupScheme.affinePoints (groupScheme b σ) Sₐ ≃* AlgebraInvolution.Points σ S)
local notation "B" => σ.similitudeCoordinateRing b

local instance affineTopology : TopologicalSpace ((G).affinePoints Sₐ) :=
  (G).affinePointsTopologicalSpace Sₐ

omit [TopologicalSpace S] [IsTopologicalRing S] in
private theorem evaluation_eq_similitudeHom (x : σ.Points S) (a : Γ((G).X.left, ⊤)) :
    (G).affinePointEvaluation Sₐ ((e).symm x) a =
      σ.similitudeHom b x ((Scheme.ΓSpecIso (CommRingCat.of B)).hom a) := by
  let f := CommAlgCat.ofHom (σ.similitudeHom b x)
  have he : (e).symm x = (algSpec (CommRingCat.of R)).map f.op := by
    apply (e).injective
    rw [MulEquiv.apply_symm_apply]
    exact ((GroupScheme.Corepresented.affinePointsEquiv_map σ.similitudeFunctor
      (σ.similitudeCorepresentableBy b) Sₐ f).trans (σ.similitudePoint_similitudeHom b x)).symm
  rw [he]
  change (((Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom) a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

omit [IsTopologicalRing S] in
private theorem continuous_values_affinePoint (v : SimilitudeVariable κ) :
    Continuous (fun x : (G).affinePoints Sₐ => σ.similitudeValues b (e x) v) := by
  let a : Γ((G).X.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of B)).inv
    (σ.similitudeQuotient b (MvPolynomial.X v))
  convert (G).continuous_affinePointEvaluation Sₐ a using 1
  funext x
  obtain ⟨y, rfl⟩ := (e).symm.surjective x
  rw [MulEquiv.apply_symm_apply, evaluation_eq_similitudeHom]
  change _ = σ.similitudeHom b y ((Scheme.ΓSpecIso (CommRingCat.of B)).hom
    ((Scheme.ΓSpecIso (CommRingCat.of B)).inv (σ.similitudeQuotient b (MvPolynomial.X v))))
  rw [Iso.inv_hom_id_apply, similitudeHom_quotient, MvPolynomial.aeval_X]

omit [Fintype κ] in
private theorem continuous_pointValues (v : SimilitudeVariable κ) :
    Continuous (fun x : σ.Points S => σ.similitudeValues b x v) := by
  let : TopologicalSpace (S ⊗[R] A) := moduleTopology S (S ⊗[R] A)
  have hcoord (i : κ) : Continuous (coordinate b (S := S) · i) :=
    IsModuleTopology.continuous_of_linearMap ((Algebra.TensorProduct.basis S b).coord i)
  have hu : Continuous (fun x : σ.Points S => x.val.1) :=
    continuous_fst.comp continuous_subtype_val
  have hm : Continuous (fun x : σ.Points S => x.val.2) :=
    continuous_snd.comp continuous_subtype_val
  cases v with
  | unit i => exact (hcoord i).comp (Units.continuous_val.comp hu)
  | unitInv i => exact (hcoord i).comp (Units.continuous_coe_inv.comp hu)
  | multiplier => exact Units.continuous_val.comp hm
  | multiplierInv => exact Units.continuous_coe_inv.comp hm

/-- The scheme point comparison respects the topology of the actual tensor-algebra
similitudes over a topological coefficient ring. -/
def affinePointsHomeomorph : (G).affinePoints Sₐ ≃ₜ* σ.Points S where
  toMulEquiv := e
  continuous_toFun := by
    let : TopologicalSpace (S ⊗[R] A) := moduleTopology S (S ⊗[R] A)
    let : ContinuousAdd (S ⊗[R] A) := IsModuleTopology.toContinuousAdd S _
    let l := (Algebra.TensorProduct.basis S b).equivFun
    have hl : Continuous l.symm := IsModuleTopology.continuous_of_linearMap l.symm.toLinearMap
    have h1 : Continuous (fun x : (G).affinePoints Sₐ => ((e x).val.1 : (S ⊗[R] A)ˣ)) := by
      apply Units.continuous_iff.mpr
      constructor
      · have h := hl.comp (continuous_pi fun i => continuous_values_affinePoint b σ
          (SimilitudeVariable.unit i))
        change Continuous (fun x : (G).affinePoints Sₐ => l.symm (l (e x).val.1.val)) at h
        simpa only [LinearEquiv.symm_apply_apply, Function.comp_def] using h
      · have h := hl.comp (continuous_pi fun i => continuous_values_affinePoint b σ
          (SimilitudeVariable.unitInv i))
        change Continuous (fun x : (G).affinePoints Sₐ => l.symm (l ((e x).val.1⁻¹).val)) at h
        simpa only [LinearEquiv.symm_apply_apply, Function.comp_def] using h
    have h2 : Continuous (fun x : (G).affinePoints Sₐ => ((e x).val.2 : Sˣ)) :=
      Units.continuous_iff.mpr
        ⟨continuous_values_affinePoint b σ SimilitudeVariable.multiplier,
          continuous_values_affinePoint b σ SimilitudeVariable.multiplierInv⟩
    exact (h1.prodMk h2).subtype_mk fun x => (e x).prop
  continuous_invFun := by
    apply ((G).continuous_affinePoints_iff Sₐ _).mpr
    intro a
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (I := σ.similitudeIdeal b)
      ((Scheme.ΓSpecIso (CommRingCat.of B)).hom a)
    have hp' : σ.similitudeQuotient b p = (Scheme.ΓSpecIso (CommRingCat.of B)).hom a := hp
    have heq (x : σ.Points S) : (G).affinePointEvaluation Sₐ ((e).symm x) a =
        MvPolynomial.eval (σ.similitudeValues b x) (MvPolynomial.map (algebraMap R S) p) := by
      rw [evaluation_eq_similitudeHom, ← hp', similitudeHom_quotient, MvPolynomial.aeval_def,
        MvPolynomial.eval₂_eq_eval_map]
    exact ((MvPolynomial.map (algebraMap R S) p).continuous_eval.comp
      (continuous_pi (continuous_pointValues b σ))).congr fun x => (heq x).symm

set_option linter.unusedSectionVars false in
@[simp]
theorem affinePointsHomeomorph_apply (x : (G).affinePoints Sₐ) :
    affinePointsHomeomorph b σ x = affinePointsEquiv b σ Sₐ x := rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
