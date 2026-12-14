import Langlands.Shimura.Unitary.InvolutionEtaleTorus
import Langlands.Shimura.Unitary.HarrisUnitaryWeilRestriction

/-! # Unitary coordinates of an involutive finite étale algebra -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

variable {k B : Type} [Field k] [CharZero k] [CommRing B] [Algebra k B]
  [Module.Finite k B] [Algebra.Etale k B] (τ : AlgebraInvolution k B)

local notation "L" => AlgebraicClosure k
local notation "C" => L ⊗[k] B
local notation "τL" => τ.baseChange L

private local instance : Finite (PrimeSpectrum C) := by
  let : IsArtinianRing C := isArtinian_of_tower L inferInstance
  infer_instance

local notation "J" => (τL).exchangeRepresentatives

variable (a : Bˣ) (ha : τ (a : B) = -(a : B))
variable (R : Type) [CommRing R] [Algebra k R] [Algebra (AlgebraicClosure k) R]
  [IsScalarTower k (AlgebraicClosure k) R]

private def dropMultiplier {G M : Type} [Group G] [Group M] {I : Type}
    (ν : G →* M) (e : G ≃* (Option I → M)) (he : ∀ x, e x none = ν x) :
    ν.ker ≃* (I → M) where
  toFun x i := e x.val (some i)
  invFun u := ⟨e.symm (fun i => i.elim 1 u), by
    change ν (e.symm _) = 1
    rw [← he, e.apply_symm_apply]; rfl⟩
  left_inv x := by
    apply Subtype.ext
    apply e.injective
    rw [e.apply_symm_apply]
    funext i
    cases i with
    | none => exact ((he x.val).trans x.property).symm
    | some i => rfl
  right_inv u := by
    funext i
    exact congrFun (e.apply_symm_apply (fun j => j.elim 1 u)) (some i)
  map_mul' x y := funext fun i => congrFun (_root_.map_mul e x.val y.val) (some i)

/-- The multiplier-one subgroup has one independent unit for each exchanged pair. -/
def etaleUnitarySplitPointsEquiv (a : Bˣ) (ha : τ (a : B) = -(a : B)) :
    (τ.baseChange R).unitary ≃* (J → Rˣ) :=
  (τ.baseChange R).unitaryEquivKernel.trans
    (dropMultiplier (τ.baseChange R).multiplier (etaleSimilitudeSplitPointsEquiv τ R a ha)
      (fun _ => rfl))

variable {R} {T : Type} [CommRing T] [Algebra k T] [Algebra (AlgebraicClosure k) T]
  [IsScalarTower k (AlgebraicClosure k) T]

theorem etaleUnitarySplitPointsEquiv_naturality (f : R →ₐ[L] T) (x : (τ.baseChange R).unitary) :
    etaleUnitarySplitPointsEquiv τ T a ha (τ.unitaryMap (f.restrictScalars k) x) =
      fun i => Units.map f.toMonoidHom (etaleUnitarySplitPointsEquiv τ R a ha x i) := by
  funext i
  change etaleSimilitudeSplitPointsEquiv τ T a ha
    ((τ.baseChange T).unitaryInclusion (τ.unitaryMap (f.restrictScalars k) x)) (some i) = _
  rw [unitaryMap_inclusion]
  exact congrFun (etaleSimilitudeSplitPointsEquiv_naturality τ a ha f
    ((τ.baseChange R).unitaryInclusion x)) (some i)

namespace SchemeModel

open CategoryTheory Opposite
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {d : ℕ} (b : Module.Basis (Fin d) k B)

local notation "G" => unitaryGroupScheme b τ
local notation "S" => CommRingCat.of (AlgebraicClosure k)
local notation "baseMap" => Spec.algebraMap k (AlgebraicClosure k)
local notation "GB" => (GroupScheme.baseChange baseMap).obj G
local notation "I" => J
local notation "W" => WeilGm.groupScheme S (I → L)

private local instance (U : CommAlgCat (AlgebraicClosure k)) : Algebra k U :=
  Algebra.compHom U (algebraMap k (AlgebraicClosure k))

private local instance (U : CommAlgCat (AlgebraicClosure k)) :
    IsScalarTower k (AlgebraicClosure k) U :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private def origPoints (U : CommAlgCat (AlgebraicClosure k)) :
    (GB).affinePoints U ≃* (τ.baseChange U).unitary :=
  (affinePointsBaseChangeMulEquiv k (AlgebraicClosure k) U G).symm.trans
    (unitaryAffinePointsEquiv b τ (CommAlgCat.of k U))

omit [CharZero k] [Module.Finite k B] [Algebra.Etale k B] in
private theorem origPoints_naturality {U V : CommAlgCat (AlgebraicClosure k)}
    (f : U ⟶ V) (x : (GB).affinePoints U) :
    origPoints τ b V ((GB).affinePointMap f x) =
      τ.unitaryMap (f.hom.restrictScalars k) (origPoints τ b U x) := by
  let e (X : CommAlgCat (AlgebraicClosure k)) := affinePointsBaseChangeMulEquiv k L X G
  let f' : CommAlgCat.of k U ⟶ CommAlgCat.of k V := CommAlgCat.ofHom (f.hom.restrictScalars k)
  have h : (e V).symm ((GB).affinePointMap f x) = (G).affinePointMap f' ((e U).symm x) := by
    apply Over.OverMorphism.ext
    simp only [e, affinePointsBaseChangeMulEquiv_symm_left, GroupScheme.affinePointMap_apply,
      Over.comp_left]
    rfl
  change (unitaryAffinePointsEquiv b τ (CommAlgCat.of k V)) ((e V).symm ((GB).affinePointMap f x)) = _
  exact (congrArg (unitaryAffinePointsEquiv b τ (CommAlgCat.of k V)) h).trans
    (unitaryAffinePointsEquiv_naturality b τ f' ((e U).symm x))

private def weilPoints (U : CommAlgCat (AlgebraicClosure k)) :
    (W).affinePoints U ≃* (I → Uˣ) :=
  (WeilGm.affineUnitsEquiv S (I → L) U).trans
    ((Units.mapEquiv (WeilGm.piTensorEquiv S I U).toMulEquiv).trans MulEquiv.piUnits)

omit [CharZero k] [Algebra.Etale k B] in
private theorem weilPoints_naturality {U V : CommAlgCat (AlgebraicClosure k)}
    (f : U ⟶ V) (x : (W).affinePoints U) :
    weilPoints τ V ((W).affinePointMap f x) =
      fun i => Units.map f.hom.toMonoidHom (weilPoints τ U x i) := by
  funext i
  apply Units.ext
  let v := WeilGm.affineUnitsEquiv S (I → L) U x
  change WeilGm.piTensorEquiv S I V
      ((WeilGm.affineUnitsEquiv S (I → L) V ((W).affinePointMap f x)).val) i =
    f.hom (WeilGm.piTensorEquiv S I U v.val i)
  have h := WeilGm.affineUnitsEquiv_naturality S (I → L) f x
  change WeilGm.affineUnitsEquiv S (I → L) V ((W).affinePointMap f x) = _ at h
  exact (congrArg (fun u : ((I → L) ⊗[L] V)ˣ => WeilGm.piTensorEquiv S I V u.val i) h).trans
    (congr_fun (WeilGm.piTensorEquiv_natural S I f.hom v.val) i)

set_option maxHeartbeats 1500000 in
/-- The unitary scheme of a finite étale algebra with an anti-invariant
unit becomes a split torus over an algebraic closure. -/
def etaleUnitarySplitTorusIso (a : Bˣ) (ha : τ (a : B) = -(a : B)) :
    GB ≅ splitTorus (Spec S) I := by
  let : IsAffine (GB).X.left := by
    change IsAffine (Limits.pullback (G).X.hom baseMap)
    infer_instance
  let : IsAffine (W).X.left := by
    change IsAffine (Spec (CommRingCat.of (WeilGm.coordinateAlgebra S (I → L))))
    infer_instance
  let e (U : CommAlgCat L) : (GB).affinePoints U ≃* (I → Uˣ) :=
    (origPoints τ b U).trans (etaleUnitarySplitPointsEquiv τ U a ha)
  have he {U V : CommAlgCat L} (f : U ⟶ V) (x : (GB).affinePoints U) :
      e V ((GB).affinePointMap f x) = fun i => Units.map f.hom.toMonoidHom (e U x i) := by
    exact (congrArg (etaleUnitarySplitPointsEquiv τ V a ha) (origPoints_naturality τ b f x)).trans
      (etaleUnitarySplitPointsEquiv_naturality τ a ha f.hom (origPoints τ b U x))
  refine (isoOfAffinePoints («G» := GB) (H := W) (fun U => (e U).trans (weilPoints τ U).symm) ?_).trans
    (WeilGm.splitIso S I)
  intro U V f x
  apply (weilPoints τ V).injective
  simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  have htarget := weilPoints_naturality τ f ((weilPoints τ U).symm (e U x))
  rw [(weilPoints τ U).apply_symm_apply] at htarget
  exact (he f x).trans htarget.symm

end SchemeModel

end Langlands.Shimura.AlgebraInvolution
