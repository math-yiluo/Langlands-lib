import Langlands.Shimura.Unitary.RationalGroupScheme
import Langlands.GroupScheme.AffinePointTopology
import Mathlib.Topology.Algebra.MvPolynomial

/-! # The affine point topology of the similitude group scheme

For a finite basis `b` of `A` over a field `k` and an involution `σ` of `A`, the points of the
similitude group scheme `SchemeModel.groupScheme b σ` over a topological commutative
`k`-algebra `S` carry the topology induced by evaluation of regular functions.
`affinePointsContinuousEquiv` identifies this group with `σ.Points S`, the similitudes of
`S ⊗_k A` with the topology of `(S ⊗_k A)ˣ × Sˣ` for the module topology on `S ⊗_k A`.
See `SimilitudeAffinePointTopology.md`.
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory Opposite MvPolynomial
open scoped CategoryTheory.MonObj TensorProduct Topology

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {k A : Type} [Field k] [Ring A] [Algebra k A]
  {κ : Type} [Fintype κ] (b : Module.Basis κ k A) (σ : AlgebraInvolution k A)
  (S : Type) [CommRing S] [Algebra k S]

local notation "G" => groupScheme b σ
local notation "SA" => CommAlgCat.of k S
local notation "E" => affinePointsEquiv b σ (CommAlgCat.of k S)

/-- A regular function evaluated at the point classified by a similitude `g` is the value of
the classifying algebra map of `g`. -/
theorem affinePointEvaluation_symm (g : (σ.baseChange S).similitudes)
    (a : Γ((G).X.left, ⊤)) :
    (G).affinePointEvaluation SA ((E).symm g) a =
      σ.similitudeHom b g
        ((Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).hom a) := by
  let f : σ.similitudeCoordinateAlgebra b ⟶ SA := CommAlgCat.ofHom (σ.similitudeHom b g)
  have h : (E).symm g = (algSpec (CommRingCat.of k)).map f.op := by
    apply (E).injective
    rw [(E).apply_symm_apply]
    exact ((GroupScheme.Corepresented.affinePointsEquiv_map (R := CommRingCat.of k)
      σ.similitudeFunctor (σ.similitudeCorepresentableBy b) SA f).trans
      (σ.similitudePoint_similitudeHom b g)).symm
  rw [h]
  change (((Spec.map (CommRingCat.ofHom f.hom.toRingHom)).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of S)).hom) a) = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- The regular function of the coordinate ring given by a variable. -/
def variableFunction (v : SimilitudeVariable κ) : Γ((G).X.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).inv
    (σ.similitudeQuotient b (X v))

/-- The variable regular functions evaluate to the coordinates of a similitude, of its
inverse, its multiplier and the inverse multiplier. -/
theorem affinePointEvaluation_variableFunction (x : (G).affinePoints SA)
    (v : SimilitudeVariable κ) :
    (G).affinePointEvaluation SA x (variableFunction b σ v) =
      σ.similitudeValues b (E x) v := by
  conv_lhs => rw [← (E).symm_apply_apply x]
  rw [affinePointEvaluation_symm, variableFunction]
  have hinv := (Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).inv_hom_id
  rw [← CommRingCat.comp_apply, hinv, CommRingCat.id_apply, similitudeHom_quotient, aeval_X]

variable [TopologicalSpace S] [IsTopologicalRing S]

local instance : TopologicalSpace ((G).affinePoints SA) :=
  (G).affinePointsTopologicalSpace SA

omit [IsTopologicalRing S] in
theorem continuous_similitudeValues_affinePointsEquiv (v : SimilitudeVariable κ) :
    Continuous (fun x : (G).affinePoints SA => σ.similitudeValues b (E x) v) := by
  exact ((G).continuous_affinePointEvaluation SA (variableFunction b σ v)).congr
    fun x => affinePointEvaluation_variableFunction b σ S x v

omit [Fintype κ] in
theorem continuous_similitudeValues [TopologicalSpace (S ⊗[k] A)] [IsModuleTopology S (S ⊗[k] A)]
    (v : SimilitudeVariable κ) :
    Continuous (fun g : (σ.baseChange S).similitudes => σ.similitudeValues b g v) := by
  have hcoord (i : κ) : Continuous (fun x : S ⊗[k] A => coordinate b x i) :=
    IsModuleTopology.continuous_of_linearMap ((Algebra.TensorProduct.basis S b).coord i)
  have hunit : Continuous (fun g : (σ.baseChange S).similitudes => g.1.1) :=
    continuous_fst.comp continuous_subtype_val
  have hmult : Continuous (fun g : (σ.baseChange S).similitudes => g.1.2) :=
    continuous_snd.comp continuous_subtype_val
  cases v with
  | unit i => exact (hcoord i).comp (Units.continuous_val.comp hunit)
  | unitInv i => exact (hcoord i).comp (Units.continuous_coe_inv.comp hunit)
  | multiplier => exact Units.continuous_val.comp hmult
  | multiplierInv => exact Units.continuous_coe_inv.comp hmult

theorem continuous_ofCoordinates [TopologicalSpace (S ⊗[k] A)] [IsModuleTopology S (S ⊗[k] A)] :
    Continuous (fun c : κ → S => ofCoordinates b c) := by
  have : ContinuousAdd (S ⊗[k] A) := IsModuleTopology.toContinuousAdd S _
  have he : (fun c : κ → S => ofCoordinates b c) =
      (Algebra.TensorProduct.basis S b).equivFun.symm := by
    funext c
    rw [ofCoordinates_eq_sum_smul, Module.Basis.equivFun_symm_apply]
  rw [he]
  exact IsModuleTopology.continuous_of_linearMap
    (Algebra.TensorProduct.basis S b).equivFun.symm.toLinearMap

/-- **The affine point topology of the similitude group scheme**: the points over a
topological commutative `k`-algebra `S` are the similitudes `σ.Points S` of `S ⊗_k A`, with
the topology of `(S ⊗_k A)ˣ × Sˣ` for the module topology on `S ⊗_k A`. -/
def affinePointsContinuousEquiv : (G).affinePoints SA ≃ₜ* σ.Points S where
  toMulEquiv := E
  continuous_toFun := by
    let _ : TopologicalSpace (S ⊗[k] A) := moduleTopology S (S ⊗[k] A)
    have _ : IsModuleTopology S (S ⊗[k] A) := ⟨rfl⟩
    have hval : Continuous (fun x : (G).affinePoints SA => ((E x).1.1 : S ⊗[k] A)) := by
      have h := (continuous_ofCoordinates b S).comp (continuous_pi fun i =>
        continuous_similitudeValues_affinePointsEquiv b σ S (SimilitudeVariable.unit i))
      simpa only [Function.comp_def, similitudeValues, ofCoordinates_coordinate] using h
    have hinv : Continuous
        (fun x : (G).affinePoints SA => (((E x).1.1⁻¹ : (S ⊗[k] A)ˣ) : S ⊗[k] A)) := by
      have h := (continuous_ofCoordinates b S).comp (continuous_pi fun i =>
        continuous_similitudeValues_affinePointsEquiv b σ S (SimilitudeVariable.unitInv i))
      simpa only [Function.comp_def, similitudeValues, ofCoordinates_coordinate] using h
    have hm : Continuous (fun x : (G).affinePoints SA => (((E x).1.2 : Sˣ) : S)) :=
      continuous_similitudeValues_affinePointsEquiv b σ S SimilitudeVariable.multiplier
    have hmi : Continuous (fun x : (G).affinePoints SA => (((E x).1.2⁻¹ : Sˣ) : S)) :=
      continuous_similitudeValues_affinePointsEquiv b σ S SimilitudeVariable.multiplierInv
    exact ((Units.continuous_iff.mpr ⟨hval, hinv⟩).prodMk
      (Units.continuous_iff.mpr ⟨hm, hmi⟩)).subtype_mk _
  continuous_invFun := by
    let _ : TopologicalSpace (S ⊗[k] A) := moduleTopology S (S ⊗[k] A)
    have _ : IsModuleTopology S (S ⊗[k] A) := ⟨rfl⟩
    change Continuous (E).symm
    apply ((G).continuous_affinePoints_iff SA _).mpr
    intro a
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective
      ((Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).hom a)
    have he : (fun g : σ.Points S => (G).affinePointEvaluation SA ((E).symm g) a) =
        fun g => eval (fun v => σ.similitudeValues b g v)
          (MvPolynomial.map (algebraMap k S) p) := by
      funext g
      refine (affinePointEvaluation_symm b σ S g a).trans ?_
      rw [← hp]
      refine (similitudeHom_quotient b σ (S := S) g p).trans ?_
      rw [aeval_def, eval₂_eq_eval_map]
    exact ((MvPolynomial.continuous_eval (MvPolynomial.map (algebraMap k S) p)).comp
      (continuous_pi fun v => continuous_similitudeValues b σ S v)).congr
      fun g => (congrFun he g).symm

@[simp] theorem affinePointsContinuousEquiv_apply (x : (G).affinePoints SA) :
    affinePointsContinuousEquiv b σ S x = E x := rfl

@[simp] theorem affinePointsContinuousEquiv_symm_apply (g : σ.Points S) :
    (affinePointsContinuousEquiv b σ S).symm g = (E).symm g := rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
