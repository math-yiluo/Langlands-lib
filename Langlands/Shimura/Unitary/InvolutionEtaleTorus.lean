import Langlands.GroupScheme.AffinePointIso
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.Torus.WeilRestrictionSplit
import Langlands.GroupScheme.Torus.WeilRestrictionGaloisPoints
import Langlands.Shimura.Unitary.InvolutionEtaleSplitting
import Langlands.Shimura.Unitary.PointsSplit
import Langlands.Shimura.Unitary.RationalGroupScheme
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.TensorProduct.Pi

/-! # Similitude coordinates after splitting an involutive étale algebra -/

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

omit [Module.Finite k B] in
private theorem baseChange_primeExchange_ne_self (a : Bˣ) (ha : τ (a : B) = -(a : B))
    (p : PrimeSpectrum C) :
    (τL).primeExchange p ≠ p := by
  let ua := Units.map (Algebra.TensorProduct.includeRight (R := k) (A := L) (B := B)).toMonoidHom a
  refine (τL).primeExchange_ne_self ua ?_ p
  change (τL) ((1 : L) ⊗ₜ[k] (a : B)) = -((1 : L) ⊗ₜ[k] (a : B))
  rw [baseChange_tmul, ha, TensorProduct.tmul_neg]

variable (a : Bˣ) (ha : τ (a : B) = -(a : B))

private def geometricPair : C ≃ₐ[L] (J → L) × (J → L) :=
  (τL).pairedFiniteEtaleAlgebraEquiv (baseChange_primeExchange_ne_self τ a ha)

variable (R : Type) [CommRing R] [Algebra k R] [Algebra (AlgebraicClosure k) R]
  [IsScalarTower k (AlgebraicClosure k) R]

private def pairCoordinates (a : Bˣ) (ha : τ (a : B) = -(a : B)) :
    R ⊗[k] B ≃ₐ[R] (J → R) × (J → R) := by
  classical
  letI : Fintype J := Fintype.ofFinite J
  let e := geometricPair τ a ha
  let c := Algebra.TensorProduct.piScalarRight L R R J
  exact (Algebra.TensorProduct.cancelBaseChange k L R R B).symm.trans
    ((Algebra.TensorProduct.congr (AlgEquiv.refl (R := R) (A₁ := R)) e).trans
      ((Algebra.TensorProduct.prodRight L R R (J → L) (J → L)).trans (AlgEquiv.prodCongr c c)))

private theorem pairCoordinates_tmul (r : R) (b : B) :
    pairCoordinates τ R a ha (r ⊗ₜ[k] b) =
      (fun j => (geometricPair τ a ha ((1 : L) ⊗ₜ[k] b)).1 j • r,
       fun j => (geometricPair τ a ha ((1 : L) ⊗ₜ[k] b)).2 j • r) := by
  simp only [pairCoordinates, AlgEquiv.trans_apply, Algebra.TensorProduct.cancelBaseChange_symm_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.prodRight_tmul, AlgEquiv.prodCongr_apply]
  rfl

private theorem pairCoordinates_involution (x : R ⊗[k] B) :
    pairCoordinates τ R a ha (τ.baseChange R x) =
      ((pairCoordinates τ R a ha x).2, (pairCoordinates τ R a ha x).1) := by
  induction x using TensorProduct.inductionOn with
  | tmul r b =>
    have h := (τL).pairedFiniteEtaleAlgebraEquiv_involution
      (baseChange_primeExchange_ne_self τ a ha) ((1 : L) ⊗ₜ[k] b)
    change geometricPair τ a ha ((τL) ((1 : L) ⊗ₜ[k] b)) = _ at h
    rw [baseChange_tmul] at h
    rw [baseChange_tmul, pairCoordinates_tmul, pairCoordinates_tmul, h]
    rfl
  | add x y hx hy =>
    simp only [_root_.map_add, hx, hy, Prod.fst_add, Prod.snd_add]
    rfl

private def optionUnitEquiv {I R : Type} [Monoid R] :
    (I → R) × R ≃* (Option I → R) where
  toFun x := fun i => i.elim x.2 x.1
  invFun x := (x ∘ Option.some, x none)
  left_inv _ := rfl
  right_inv _ := by funext i; cases i <;> rfl
  map_mul' _ _ := by funext i; cases i <;> rfl

/-- In paired coordinates, the similitude group has one unit per pair and
one unit for the common multiplier. -/
def etaleSimilitudeSplitPointsEquiv (a : Bˣ) (ha : τ (a : B) = -(a : B)) :
    τ.Points R ≃* (Option J → Rˣ) :=
  let P := CentralExchangeSplitting.ofAlgebraProduct (τ.baseChange R) (pairCoordinates τ R a ha)
    (pairCoordinates_involution τ a ha R)
  P.similitudesEquiv.trans ((MulEquiv.prodCongr MulEquiv.piUnits (MulEquiv.refl Rˣ)).trans optionUnitEquiv)

variable {R} {T : Type} [CommRing T] [Algebra k T] [Algebra (AlgebraicClosure k) T]
  [IsScalarTower k (AlgebraicClosure k) T]

private theorem firstPairCoordinates_map (f : R →ₐ[L] T) (x : R ⊗[k] B) (j : J) :
    (pairCoordinates τ T a ha (changeCoefficients (f.restrictScalars k) x)).1 j =
      f ((pairCoordinates τ R a ha x).1 j) := by
  induction x using TensorProduct.inductionOn with
  | tmul r b =>
    simp only [changeCoefficients_tmul, pairCoordinates_tmul, Algebra.smul_def, _root_.map_mul,
      AlgHom.commutes]
    rfl
  | add x y hx hy =>
    simp only [_root_.map_add, Prod.fst_add, Pi.add_apply, hx, hy]

theorem etaleSimilitudeSplitPointsEquiv_naturality (f : R →ₐ[L] T) (x : τ.Points R) :
    etaleSimilitudeSplitPointsEquiv τ T a ha (τ.pointsMap (f.restrictScalars k) x) =
      fun i => Units.map f.toMonoidHom (etaleSimilitudeSplitPointsEquiv τ R a ha x i) := by
  funext i
  apply Units.ext
  cases i with
  | none => rfl
  | some j => exact firstPairCoordinates_map τ a ha f (x.val.1 : R ⊗[k] B) j

namespace SchemeModel

open CategoryTheory Opposite
open _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {d : ℕ} (b : Module.Basis (Fin d) k B)

local notation "G" => groupScheme b τ
local notation "S" => CommRingCat.of (AlgebraicClosure k)
local notation "baseMap" => Spec.algebraMap k (AlgebraicClosure k)
local notation "GB" => (GroupScheme.baseChange baseMap).obj G
local notation "I" => Option J
local notation "W" => WeilGm.groupScheme S (I → L)

private local instance (U : CommAlgCat (AlgebraicClosure k)) : Algebra k U :=
  Algebra.compHom U (algebraMap k (AlgebraicClosure k))

private local instance (U : CommAlgCat (AlgebraicClosure k)) :
    IsScalarTower k (AlgebraicClosure k) U :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

private def origPoints (U : CommAlgCat (AlgebraicClosure k)) :
    (GB).affinePoints U ≃* τ.Points U :=
  (affinePointsBaseChangeMulEquiv k (AlgebraicClosure k) U G).symm.trans
    (affinePointsEquiv b τ (CommAlgCat.of k U))

omit [CharZero k] [Module.Finite k B] [Algebra.Etale k B] in
private theorem origPoints_naturality {U V : CommAlgCat (AlgebraicClosure k)}
    (f : U ⟶ V) (x : (GB).affinePoints U) :
    origPoints τ b V ((GB).affinePointMap f x) =
      τ.pointsMap (f.hom.restrictScalars k) (origPoints τ b U x) := by
  let e (X : CommAlgCat (AlgebraicClosure k)) := affinePointsBaseChangeMulEquiv k L X G
  let f' : CommAlgCat.of k U ⟶ CommAlgCat.of k V := CommAlgCat.ofHom (f.hom.restrictScalars k)
  have h : (e V).symm ((GB).affinePointMap f x) = (G).affinePointMap f' ((e U).symm x) := by
    apply Over.OverMorphism.ext
    simp only [e, affinePointsBaseChangeMulEquiv_symm_left, GroupScheme.affinePointMap_apply,
      Over.comp_left]
    rfl
  change (affinePointsEquiv b τ (CommAlgCat.of k V)) ((e V).symm ((GB).affinePointMap f x)) = _
  exact (congrArg (affinePointsEquiv b τ (CommAlgCat.of k V)) h).trans
    (affinePointsEquiv_naturality b τ f' ((e U).symm x))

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
/-- The similitude scheme of a finite étale algebra with an anti-invariant
unit becomes a split torus over an algebraic closure. -/
def etaleSimilitudeSplitTorusIso (a : Bˣ) (ha : τ (a : B) = -(a : B)) :
    GB ≅ splitTorus (Spec S) I := by
  let : IsAffine (GB).X.left := by
    change IsAffine (Limits.pullback (G).X.hom baseMap)
    infer_instance
  let : IsAffine (W).X.left := by
    change IsAffine (Spec (CommRingCat.of (WeilGm.coordinateAlgebra S (I → L))))
    infer_instance
  let e (U : CommAlgCat L) : (GB).affinePoints U ≃* (I → Uˣ) :=
    (origPoints τ b U).trans (etaleSimilitudeSplitPointsEquiv τ U a ha)
  have he {U V : CommAlgCat L} (f : U ⟶ V) (x : (GB).affinePoints U) :
      e V ((GB).affinePointMap f x) = fun i => Units.map f.hom.toMonoidHom (e U x i) := by
    exact (congrArg (etaleSimilitudeSplitPointsEquiv τ V a ha) (origPoints_naturality τ b f x)).trans
      (etaleSimilitudeSplitPointsEquiv_naturality τ a ha f.hom (origPoints τ b U x))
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
