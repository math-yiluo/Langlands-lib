import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeTwistedAdelicConjugator
import Langlands.BaseChange.Unitary.SimilitudeOrdinaryStableConjugator
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramNorm
import Langlands.GroupScheme.AffineWeilUnit

/-! # The algebra coordinates of stable norms -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k B : Type} [Field k] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (s : AlgebraInvolution k B)
  (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]

local notation "G" => globalSimilitudeGroup b s
local notation "H" => restrictedSimilitudeGroup b s L
local notation "T[" R "]" => CommAlgCat.of k R
local notation "F[" R "]" => L ⊗[k] R
local notation "t[" R "]" => s.baseChange (F[R])
local notation "e[" R "]" => AffineWeil.unitGroundPointsEquiv k L G (T[R])

/-- The algebra model of the points of the restriction of scalars. -/
def upperGramPoints (R : Type) [CommRing R] [Algebra k R] :
    (H).affinePoints (T[R]) ≃* (t[R]).similitudes :=
  (e[R]).trans (affinePointsEquiv b s (T[F[R]]))

local notation "E[" R "]" => upperGramPoints b s L R

variable {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

private theorem groundPoints_map (f : R →ₐ[k] S) (x : (H).affinePoints (T[R])) :
    e[S] ((H).affinePointMap (CommAlgCat.ofHom f) x) =
      (G).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L f).restrictScalars k)) (e[R] x) := by
  let u := affinePointsBaseChangeMulEquiv k L (F[S]) G
  apply u.injective
  change u (u.symm _) = u _
  rw [MulEquiv.apply_symm_apply]
  change _ = affinePointsBaseChangeMulEquiv k L (F[S]) G _
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  have h := AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) f x
  simpa only [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    using! h

theorem upperGramPoints_map (f : R →ₐ[k] S) (x : (H).affinePoints (T[R])) :
    E[S] ((H).affinePointMap (CommAlgCat.ofHom f) x) =
      s.pointsMap (tensorMap k L f) (E[R] x) := by
  unfold upperGramPoints
  rw [MulEquiv.trans_apply, groundPoints_map]
  exact affinePointsEquiv_naturality b s (CommAlgCat.ofHom (tensorMap k L f)) _

theorem upperGramPoints_twist (σ : L ≃ₐ[k] L) (x : (H).affinePoints (T[R])) :
    E[R] ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G σ) (T[R]) x) =
      s.pointsMap (coefficientConjugate k L R σ) (E[R] x) := by
  unfold upperGramPoints
  rw [MulEquiv.trans_apply, AffineWeil.unitGaloisAction_groundPoints]
  exact affinePointsEquiv_naturality b s (CommAlgCat.ofHom (coefficientConjugate k L R σ)) _

theorem upperGramPoints_unit (x : (G).affinePoints (T[R])) :
    E[R] ((G).affinePointsTarget (AffineWeil.unit k L G) (T[R]) x) =
      s.pointsMap (cyclicInclusion k L R) (affinePointsEquiv b s (T[R]) x) := by
  unfold upperGramPoints
  rw [MulEquiv.trans_apply, AffineWeil.unitGroundPointsEquiv_unit]
  exact affinePointsEquiv_naturality b s (CommAlgCat.ofHom (cyclicInclusion k L R)) _

variable {F : Type} [Field F] [Algebra k F] [Infinite F]

private theorem upperGramPoints_of_geometricConjugate
    {U : Type} [Field U] [Algebra k U] [Algebra F U] [IsScalarTower k F U]
    {x y : (H).affinePoints (T[F])}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _)
      ((H).affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F U).restrictScalars k)) x)
      ((H).affinePointMap (CommAlgCat.ofHom ((Algebra.ofId F U).restrictScalars k)) y)) :
    (t[F]).multiplier (E[F] x) = (t[F]).multiplier (E[F] y) ∧
      IsConj ((t[F]).underlyingUnit (E[F] x)) ((t[F]).underlyingUnit (E[F] y)) := by
  let f : F →ₐ[k] U := (Algebra.ofId F U).restrictScalars k
  let φ := tensorMap k L f
  obtain ⟨w, -, hw⟩ := h
  change w⁻¹ * (H).affinePointMap (CommAlgCat.ofHom f) x * w =
    (H).affinePointMap (CommAlgCat.ofHom f) y at hw
  have hu := congrArg (E[U]) hw
  rw [map_mul, map_mul, map_inv, upperGramPoints_map b s L f x, upperGramPoints_map b s L f y] at hu
  let X : (t[U]).similitudes := s.pointsMap φ (E[F] x)
  let Y : (t[U]).similitudes := s.pointsMap φ (E[F] y)
  change (E[U] w)⁻¹ * X * E[U] w = Y at hu
  constructor
  · have hc := congrArg (t[U]).multiplier hu
    rw [map_mul, map_mul, map_inv] at hc
    rw [mul_comm _ ((t[U]).multiplier (E[U] w)), ← mul_assoc, mul_inv_cancel, one_mul] at hc
    have hi : Function.Injective φ := Module.Flat.lTensor_preserves_injective_linearMap
      (M := L) f.toLinearMap f.injective
    exact Units.map_injective hi hc
  · have hc := congrArg (t[U]).underlyingUnit hu
    rw [map_mul, map_mul, map_inv] at hc
    have hφ : IsConj (coefficientUnits φ ((t[F]).underlyingUnit (E[F] x)))
        (coefficientUnits φ ((t[F]).underlyingUnit (E[F] y))) :=
      isConj_iff.mpr ⟨((t[U]).underlyingUnit (E[U] w))⁻¹, by rw [inv_inv]; exact hc⟩
    have hr := (reorderUnits k L B U).toMonoidHom.map_isConj hφ
    dsimp only [MulEquiv.coe_toMonoidHom, φ] at hr
    rw [← reorderUnits_naturality, ← reorderUnits_naturality] at hr
    let a := reorderUnits k L B F
    have ha : IsConj (a ((t[F]).underlyingUnit (E[F] x))) (a ((t[F]).underlyingUnit (E[F] y))) := by
      let : FiniteDimensional k B := Module.Finite.of_basis b
      let u := Units.mapEquiv (gramCancelBaseChangeAlg (k := k) (B := L ⊗[k] B)
        (F := F) (E := U)).toRingEquiv.toMulEquiv
      apply Langlands.isConj_of_isConj_tensorProduct (k := F) (L := U)
      have he (v : (F ⊗[k] (L ⊗[k] B))ˣ) : u (extendUnit U v) = coefficientUnits f v :=
        gramCancelBaseChange_extendUnit v
      rw [← he, ← he] at hr
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using!
        u.symm.toMonoidHom.map_isConj hr
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      a.symm.toMonoidHom.map_isConj ha

theorem upperGramPoints_of_stablyConjugate
    {x y : (H).affinePoints (T[F])} (h : SimilitudeStablyConjugate x y) :
    (t[F]).multiplier (E[F] x) = (t[F]).multiplier (E[F] y) ∧
      IsConj ((t[F]).underlyingUnit (E[F] x)) ((t[F]).underlyingUnit (E[F] y)) :=
  upperGramPoints_of_geometricConjugate b s L (U := AlgebraicClosure F) h

open Langlands.Global.AdelicGroupPoints NumberField

variable [NumberField k]

private theorem adelic_tensor_ext {x y : L ⊗[k] Adeles k}
    (h : ∀ v : Place k, tensorMap k L (adeleProjection k v) x =
      tensorMap k L (adeleProjection k v) y) : x = y := by
  let β := Module.finBasis k L
  apply (Algebra.TensorProduct.comm k L (Adeles k)).injective
  apply (β.baseChange (Adeles k)).repr.injective
  apply Finsupp.ext
  intro i
  have he (v : Place k) (z : L ⊗[k] Adeles k) :
      adeleProjection k v ((β.baseChange (Adeles k)).repr
        (Algebra.TensorProduct.comm k L (Adeles k) z) i) =
      (β.baseChange (placeCompletion k v)).repr
        (Algebra.TensorProduct.comm k L (placeCompletion k v)
          (tensorMap k L (adeleProjection k v) z)) i := by
    induction z using TensorProduct.inductionOn with
    | tmul a r => simp [tensorMap]
    | add a c ha hc => simp only [map_add, Finsupp.add_apply, ha, hc]
  have heq (v : Place k) :
      adeleProjection k v ((β.baseChange (Adeles k)).repr (Algebra.TensorProduct.comm k L (Adeles k) x) i) =
      adeleProjection k v ((β.baseChange (Adeles k)).repr (Algebra.TensorProduct.comm k L (Adeles k) y) i) :=
    (he v x).trans
    (by rw [h v]; exact (he v y).symm)
  apply Prod.ext
  · funext v
    exact heq (.inl v)
  · apply IsDedekindDomain.FiniteAdeleRing.ext
    intro v
    exact heq (.inr v)

theorem upperGramPoints_of_adelicStableClass
    {x : RationalGroupPoints k H} {y : AdelicGroupPoints k H}
    (h : IsSimilitudeAdelicStableClass x y) :
    let x' := E[Adeles k] (rational k H x)
    let y' := E[Adeles k] y
    (t[Adeles k]).multiplier x' = (t[Adeles k]).multiplier y' ∧
      ∀ v : Place k, let f := tensorMap k L (adeleProjection k v)
        IsConj (coefficientUnits f ((t[Adeles k]).underlyingUnit x'))
          (coefficientUnits f ((t[Adeles k]).underlyingUnit y')) := by
  intro x' y'
  have he (v : Place k) : let f := tensorMap k L (adeleProjection k v)
      Units.map f.toMonoidHom ((t[Adeles k]).multiplier x') =
        Units.map f.toMonoidHom ((t[Adeles k]).multiplier y') ∧
      IsConj (coefficientUnits f ((t[Adeles k]).underlyingUnit x'))
        (coefficientUnits f ((t[Adeles k]).underlyingUnit y')) := by
    have hm (u : AdelicGroupPoints k H) : E[placeCompletion k v] (atPlace k H v u) =
        s.pointsMap (tensorMap k L (adeleProjection k v)) (E[Adeles k] u) :=
      upperGramPoints_map b s L (adeleProjection k v) u
    cases v with
    | inl v =>
      let : Infinite v.Completion := Infinite.of_injective _ (algebraMap k v.Completion).injective
      have hm' (u : AdelicGroupPoints k H) : E[v.Completion] (atPlace k H (.inl v) u) =
          s.pointsMap (tensorMap k L (adeleProjection k (.inl v))) (E[Adeles k] u) := hm u
      have hu := upperGramPoints_of_stablyConjugate b s L (h.1 v)
      rw [hm', hm'] at hu
      exact hu
    | inr v =>
      have hm' (u : AdelicGroupPoints k H) : E[FiniteCompletion k v] (atPlace k H (.inr v) u) =
          s.pointsMap (tensorMap k L (adeleProjection k (.inr v))) (E[Adeles k] u) := hm u
      have hu := upperGramPoints_of_stablyConjugate b s L (h.2 v)
      rw [hm', hm'] at hu
      exact hu
  exact ⟨Units.ext (adelic_tensor_ext L fun v => congrArg Units.val (he v).1), fun v => (he v).2⟩

/-- For principal points a single finite place suffices for the algebra equations. -/
theorem upperGramPoints_of_stablePrincipal (v : Langlands.Global.FinitePlace k)
    {x y : RationalGroupPoints k H}
    (h : SimilitudeStablyConjugate
      (atPlace k H (.inr v) (rational k H x))
      (atPlace k H (.inr v) (rational k H y))) :
    (t[k]).multiplier (E[k] x) = (t[k]).multiplier (E[k] y) ∧
      IsConj ((t[k]).underlyingUnit (E[k] x)) ((t[k]).underlyingUnit (E[k] y)) := by
  let U := AlgebraicClosure (FiniteCompletion k v)
  let a := CommAlgCat.ofHom (Algebra.ofId k (Adeles k))
  let p : T[Adeles k] ⟶ T[FiniteCompletion k v] := CommAlgCat.ofHom
    (show Adeles k →ₐ[k] FiniteCompletion k v from adeleProjection k (.inr v))
  let c := CommAlgCat.ofHom ((Algebra.ofId (FiniteCompletion k v) U).restrictScalars k)
  let f := CommAlgCat.ofHom ((Algebra.ofId k U).restrictScalars k)
  have he (z : RationalGroupPoints k H) :
      (H).affinePointMap c (atPlace k H (.inr v) (rational k H z)) = (H).affinePointMap f z := by
    change ((H).affinePointMap c).comp (((H).affinePointMap p).comp ((H).affinePointMap a)) z = _
    rw [← GroupScheme.affinePointMap_comp, ← GroupScheme.affinePointMap_comp]
    congr 2
  change IsTwistedConjugate ⊤ (MonoidHom.id _)
    ((H).affinePointMap c (atPlace k H (.inr v) (rational k H x)))
    ((H).affinePointMap c (atPlace k H (.inr v) (rational k H y))) at h
  rw [he, he] at h
  exact upperGramPoints_of_geometricConjugate b s L (F := k) (U := U) h

end Langlands.BaseChange.Unitary
