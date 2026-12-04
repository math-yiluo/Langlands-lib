import Langlands.AbelianScheme.ArtinianConstantHodgeNaturality
import Langlands.AbelianScheme.ArtinianMarkedHodgeReference
import Langlands.AlgebraicGeometry.FirstOrderCoefficientAlgebras
import Langlands.LinearAlgebra.FiniteCoefficientGraphs

/-! # Naturality of the marked Hodge graph parameter -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham
open Langlands.AlgebraicGeometry.FirstOrderLifts
open Langlands.LinearAlgebra SquareZeroTensorGraph
open scoped TensorProduct CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
set_option quotPrecheck false

namespace Langlands.AbelianScheme

variable {k : Type u} [Field k] [Algebra ℚ k]
  (A : AbelianScheme (Spec (CommRingCat.of k))) (U : Scheme.AffineOpenCover.{u} A.X.left)
  [Finite U.I₀] (β : U.I₀ → U.I₀)
  (hβ : ∀ i, coverOpens U i ≤ ι[A.X].left ⁻¹ᵁ coverOpens U (β i))
  (hInv : Function.Involutive β)
  {Q : Submodule k (H1 A.X.hom U)} (hQ : IsCompl (hodgeF1 A.X.hom U) Q)

local notation "F" => hodgeF1 A.X.hom U
local notation "R[" n "]" => TrivSqZeroExt k (Fin n → k)
local notation "J[" n "]" => TrivSqZeroExt.kerIdeal k (Fin n → k)
local notation "const" n => (baseChange (scalarBaseMap (R := k) R[n])).obj A
local notation "cover" n => scalarAffineCover A.X.hom R[n] U
local notation "f" n => scalarStructure A.X.hom R[n]
local notation "E" n => constantHodgeCoordinates A U (R := R[n]) (β := β) (hβ := hβ) (hInv := hInv) (hQ := hQ)

/-- The linear graph parameter of a complemented lift of the constant Hodge step. -/
def constantHodgeGraphEquiv (n : ℕ) :
    LiftedHodgeSummands (I := J[n]) (B := const n) (cover n) ≃ (F →ₗ[k] (Fin n → k) ⊗[k] Q) :=
  (constantHodgeLiftsEquiv A U β hβ hInv hQ (Fin n → k)).trans SquareZeroTensorGraph.equiv

local notation "GE" n => constantHodgeGraphEquiv A U β hβ hInv hQ n

/-- The submodule parametrized by a graph is the image of the split graph
under the constant de Rham coordinates. -/
theorem constantHodgeGraphEquiv_symm_val (n : ℕ) (g : F →ₗ[k] (Fin n → k) ⊗[k] Q) :
    ((GE n).symm g).val = (SquareZeroTensorGraph.lift g).val.map (E n).toLinearMap := by
  let N := (SquareZeroTensorGraph.lift g).val
  let e := E n
  change N.comap e.symm.toLinearMap = N.map e.toLinearMap
  exact (Submodule.map_equiv_eq_comap_symm e N).symm

variable {n m : ℕ} (φ : (Fin n → k) →ₗ[k] (Fin m → k))

local notation "φₐ" => coefficientAlgebra φ
local notation "gmap" => mapGraphCoefficients φ

private theorem transportedSpan_eq {R T X X' H H' H'' : Type*} [CommRing R] [CommRing T]
    [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module T X']
    [AddCommGroup H] [Module R H] [AddCommGroup H'] [Module T H'] [AddCommGroup H''] [Module T H'']
    (p : X → X') (e : X →ₗ[R] H) (e' : X' →ₗ[T] H') (L : H' →ₗ[T] H'') (S : H → H'')
    (N : Submodule R X) (h : ∀ x, L (e' (p x)) = S (e x)) :
    ((Submodule.span T (p '' (N : Set X))).map e').map L =
      Submodule.span T (S '' ((N.map e) : Set H)) := by
  simp only [Submodule.map_span, Submodule.map_coe, Set.image_image]
  simp only [h]

omit [Algebra ℚ k] in
private theorem scalarGraphSpan {P₀ P₁ H H' H'' : Type u}
    [AddCommGroup P₀] [Module k P₀] [AddCommGroup P₁] [Module k P₁]
    [AddCommGroup H] [Module R[n] H] [AddCommGroup H'] [Module R[m] H'] [AddCommGroup H''] [Module R[m] H'']
    (g : P₀ →ₗ[k] (Fin n → k) ⊗[k] P₁)
    (e : ((R[n] ⊗[k] P₀) × (R[n] ⊗[k] P₁)) →ₗ[R[n]] H)
    (e' : ((R[m] ⊗[k] P₀) × (R[m] ⊗[k] P₁)) →ₗ[R[m]] H')
    (L : H' →ₗ[R[m]] H'') (S : H → H'')
    (h : ∀ x, L (e' ((coefficientMap φ (V := P₀)).prodMap (coefficientMap φ (V := P₁)) x)) = S (e x)) :
    (((SquareZeroTensorGraph.lift (gmap g)).val.map e').map L) =
      Submodule.span R[m] (S '' ((SquareZeroTensorGraph.lift g).val.map e : Set H)) := by
  let Fφ := (coefficientMap φ (V := P₀)).prodMap (coefficientMap φ (V := P₁))
  let M := (SquareZeroTensorGraph.lift g).val
  have hg : (SquareZeroTensorGraph.lift (gmap g)).val = Submodule.span R[m] (Fφ '' (M : Set _)) :=
    (span_coefficientMap_lift φ g).symm
  rw [hg]
  exact transportedSpan_eq Fφ e e' L S M h

omit [Algebra ℚ k] in
private theorem coefficientAlgHom_linearMap :
    letI := φₐ
    letI := coefficientAlgebra_tower φ
    (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap = (TrivSqZeroExt.map φ).toLinearMap := by
  let := φₐ
  let := coefficientAlgebra_tower φ
  apply LinearMap.ext
  intro r
  rfl

/-- The scalar composition of constant coordinates at the split square-zero
coefficient algebras. The instantiated general statement is compared with
this one by explicit congruence on the unapplied maps, which keeps the kernel
from unfolding the de Rham maps themselves. -/
private theorem constantHodgeCoordinates_scalar_comp_split
    [Algebra R[n] R[m]] [IsScalarTower k R[n] R[m]]
    (p : R[n] ⊗[k] ↥F) (q : R[n] ⊗[k] Q) :
    scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U
      ((E m) (TensorProduct.map (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap LinearMap.id p,
        TensorProduct.map (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap LinearMap.id q)) =
      scalarPullbackH1 (f n) R[m] (cover n) ((E n) (p, q)) := by
  have h := constantHodgeCoordinates_scalar_comp (R := R[n]) (T := R[m]) A U β hβ hInv hQ p q
  refine Eq.trans ?_ (h.trans ?_)
  · refine congr (congr rfl rfl) (congr (congr rfl rfl) ?_)
    refine congr (congrArg Prod.mk ?_) ?_
    · exact congr (congr rfl rfl) rfl
    · exact congr (congr rfl rfl) rfl
  · rfl

private theorem constantHodgeCoordinates_coefficients
    [Algebra R[n] R[m]] [IsScalarTower k R[n] R[m]]
    (hφ : (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap = (TrivSqZeroExt.map φ).toLinearMap)
    (x : (R[n] ⊗[k] ↥F) × (R[n] ⊗[k] Q)) :
    scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U
      ((E m) ((coefficientMap φ x.1, coefficientMap φ x.2))) =
        scalarPullbackH1 (f n) R[m] (cover n) ((E n) x) := by
  obtain ⟨p, q⟩ := x
  have hp : coefficientMap φ p =
      TensorProduct.map (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap LinearMap.id p :=
    (congrArg (fun t : R[n] →ₗ[k] R[m] =>
      TensorProduct.map t (LinearMap.id : ↥F →ₗ[k] ↥F) p) hφ).symm
  have hq : coefficientMap φ q =
      TensorProduct.map (IsScalarTower.toAlgHom k R[n] R[m]).toLinearMap LinearMap.id q :=
    (congrArg (fun t : R[n] →ₗ[k] R[m] =>
      TensorProduct.map t (LinearMap.id : ↥Q →ₗ[k] ↥Q) q) hφ).symm
  refine Eq.trans ?_ (constantHodgeCoordinates_scalar_comp_split A U β hβ hInv hQ p q)
  exact congrArg (fun z => scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U ((E m) z))
    (Prod.ext hp hq)

private theorem constantHodgeGraph_scalar_span (g : F →ₗ[k] (Fin n → k) ⊗[k] Q) :
    letI := φₐ
    letI := coefficientAlgebra_tower φ
    (((SquareZeroTensorGraph.lift (gmap g)).val.map (E m).toLinearMap).map
        (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U)) =
      Submodule.span R[m] (scalarPullbackH1 (f n) R[m] (cover n) ''
        ((SquareZeroTensorGraph.lift g).val.map (E n).toLinearMap).carrier) := by
  let := φₐ
  let := coefficientAlgebra_tower φ
  let L := scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U
  let S := scalarPullbackH1 (f n) R[m] (cover n)
  let e := (E n).toLinearMap
  let e' := (E m).toLinearMap
  exact scalarGraphSpan φ g e e' L S
    (constantHodgeCoordinates_coefficients A U β hβ hInv hQ φ (coefficientAlgHom_linearMap φ))

local notation "c" => scalarCompReductionIso (R := R[n]) (T := R[m]) (J := J[m]) A

private theorem scalarCompPullbackH1_injective :
    letI := φₐ
    letI := coefficientAlgebra_tower φ
    Function.Injective (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U) := by
  let := φₐ
  let := coefficientAlgebra_tower φ
  let Aₙₘ := (baseChange (scalarBaseMap (R := R[n]) R[m])).obj (const n)
  let Uₙₘ := scalarAffineCover (f n) R[m] (cover n)
  let hJ := kerIdeal_mul_self k m
  let C := deRhamRationalPullbackEquiv (A := Aₙₘ) (B := const m) hJ Uₙₘ (cover m) c
  have hL : scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U = C.toLinearMap := by
    refine (scalarCompPullbackH1_eq_deRhamPullback A U hJ).trans ?_
    exact (deRhamRationalPullback_ofHom (A := Aₙₘ) (B := const m) hJ Uₙₘ (cover m) _).symm
  change Function.Injective (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U)
  rw [hL]
  exact C.injective

private theorem parameter_eq_of_map_eq {R H H' G X : Type*} [CommRing R] [AddCommGroup H]
    [Module R H] [AddCommGroup H'] [Module R H'] (equiv : X ≃ G) (val : X → Submodule R H)
    (hval : Function.Injective val) (L : H →ₗ[R] H') (hL : Function.Injective L)
    {N : X} {g : G} (h : (val N).map L = (val (equiv.symm g)).map L) :
    equiv N = g :=
  (congrArg equiv (hval ((Submodule.map_injective_of_injective hL) h))).trans
    (equiv.apply_symm_apply g)

private theorem constantHodgeGraphEquiv_lift_map
    (M : LiftedHodgeSummands (I := J[n]) (B := const n) (cover n)) :
    (SquareZeroTensorGraph.lift ((GE n) M)).val.map (E n).toLinearMap = M.val :=
  (constantHodgeGraphEquiv_symm_val A U β hβ hInv hQ n ((GE n) M)).symm.trans
    (congrArg Subtype.val ((GE n).symm_apply_apply M))

private theorem constantHodgeGraphEquiv_symm_scalar_span
    (M : LiftedHodgeSummands (I := J[n]) (B := const n) (cover n)) :
    letI := φₐ
    letI := coefficientAlgebra_tower φ
    ((GE m).symm (gmap ((GE n) M))).val.map (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U) =
      Submodule.span R[m] (scalarPullbackH1 (f n) R[m] (cover n) '' M.val.carrier) := by
  let := φₐ
  let := coefficientAlgebra_tower φ
  exact (congrArg (Submodule.map (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U))
      (constantHodgeGraphEquiv_symm_val A U β hβ hInv hQ m (gmap ((GE n) M)))).trans
    ((constantHodgeGraph_scalar_span A U β hβ hInv hQ φ ((GE n) M)).trans
      (congrArg (fun N => Submodule.span R[m] (scalarPullbackH1 (f n) R[m] (cover n) '' N.carrier))
        (constantHodgeGraphEquiv_lift_map A U β hβ hInv hQ M)))

/-- A lift identified with the scalar span of a given step has the
coefficient-wise image of the original graph parameter. -/
theorem constantHodgeGraphEquiv_scalar
    (M : LiftedHodgeSummands (I := J[n]) (B := const n) (cover n))
    (M' : LiftedHodgeSummands (I := J[m]) (B := const m) (cover m)) :
    letI := φₐ
    letI := coefficientAlgebra_tower φ
    M'.val.map (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U) =
        Submodule.span R[m] (scalarPullbackH1 (f n) R[m] (cover n) '' M.val.carrier) →
      (GE m) M' = gmap ((GE n) M) := by
  let := φₐ
  let := coefficientAlgebra_tower φ
  intro hscalar
  exact parameter_eq_of_map_eq (GE m) Subtype.val Subtype.val_injective
    (scalarCompPullbackH1 (R := R[n]) (T := R[m]) A U) (scalarCompPullbackH1_injective A U φ)
    (hscalar.trans (constantHodgeGraphEquiv_symm_scalar_span A U β hβ hInv hQ φ M).symm)

end Langlands.AbelianScheme
