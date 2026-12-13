import Langlands.BaseChange.Unitary.SimilitudeCentralizerDescent
import Langlands.BaseChange.Unitary.SimilitudeNormDeformation
import Langlands.BaseChange.CyclicAlgebraSplit
import Langlands.BaseChange.CyclicTupleConjugacy
import Langlands.GroupScheme.AffinePointPiProducts
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # The geometric twisted orbit in a stable norm fibre -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Fin.NatCast
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

section Shift

variable {X Y : Type} [Group X] [Group Y] {m : ℕ}

private theorem tuple_norm_zero (y : Fin (m + 1) → X) :
    similitudeOrderedNorm (cyclicTupleShift X m) (m + 1) y 0 = (List.ofFn y).prod := by
  let p := Pi.evalMonoidHom (fun _ : Fin (m+1) => X) 0
  have h (r : ℕ) (i : Fin (m + 1)) : ((cyclicTupleShift X m)^[r]) y i = y (i + r) := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      change ((cyclicTupleShift X m)^[r]) y (finRotate (m+1) i) = _
      rw [ih, finRotate_apply, Nat.cast_succ, add_right_comm i 1 _, add_assoc]
  change p (similitudeOrderedNorm (cyclicTupleShift X m) (m + 1) y) = (List.ofFn y).prod
  rw [similitudeOrderedNorm, map_list_prod, List.map_map, List.ofFn_eq_map,
    ← show (List.finRange (m + 1)).map Fin.val = List.range (m+1) by simp, List.map_map]
  congr 2
  funext i
  change ((cyclicTupleShift X m)^[i.val]) y 0 = y i
  rw [h, zero_add, Fin.cast_val_eq_self]

/-- In cyclic coordinates, ordinary conjugacy of the full norms suffices for
twisted conjugacy. Only the zeroth norm component is needed. -/
theorem exists_twistedConj_of_cyclicCoordinates {d : ℕ} (hd : 0 < d)
    (θ : Y →* Y) (e : Y ≃* (Fin d → X))
    (he : ∀ y i, e (θ y) i = e y (finRotate d i)) {a b : Y}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _) (similitudeOrderedNorm θ d a)
      (similitudeOrderedNorm θ d b)) : ∃ c, twistedConj θ c a = b := by
  cases d with
  | zero => exact (lt_irrefl _ hd).elim
  | succ m =>
    have he' (y : Y) : e (θ y) = cyclicTupleShift X m (e y) := funext (he y)
    have hn (y : Y) : e (similitudeOrderedNorm θ (m+1) y) 0 = (List.ofFn (e y)).prod := by
      rw [← tuple_norm_zero]
      exact congrFun (map_similitudeOrderedNorm θ _ e.toMonoidHom he' (m+1) y) 0
    obtain ⟨x, -, hx⟩ := h
    have hc : IsConj (List.ofFn (e a)).prod (List.ofFn (e b)).prod := by
      rw [← hn a, ← hn b, isConj_iff]
      refine ⟨(e x 0)⁻¹, ?_⟩
      rw [inv_inv, ← hx, map_mul, map_mul, map_inv, MonoidHom.id_apply]
      rfl
    obtain ⟨z, hz⟩ := (cyclicTupleConjugacy X m (e a) (e b)).mpr hc
    refine ⟨e.symm z, e.injective ?_⟩
    rw [twistedConj, map_mul, map_mul, map_inv, he', e.apply_symm_apply]
    exact hz

end Shift

variable {k L K : Type} [Field k] [Field L] [Field K] [Algebra k L] [Algebra k K]
  [FiniteDimensional k L] (G : GroupScheme (Spec (CommRingCat.of k)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "W" => weilGroup k L G
local notation "A" => CommAlgCat.of k K
local notation "J" => AffineWeil.unit k L G
local notation "act" => unitGaloisAut k L G

omit [FiniteDimensional k L] in
private theorem tensor_comm_conjugate (σ : L ≃ₐ[k] L) (x : L ⊗[k] K) :
    Algebra.TensorProduct.comm k L K (TensorGaloisPoint.coefficientConjugate k L K σ x) =
      tensorFactorAut K σ (Algebra.TensorProduct.comm k L K x) := by
  induction x using TensorProduct.inductionOn with
  | tmul => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

set_option maxHeartbeats 900000 in
/-- Over algebraically closed coefficients the actual cyclic Weil restriction
is a product with the generator acting by rotation. -/
theorem exists_cyclicWeilCoordinates [IsAlgClosed K] (σ : L ≃ₐ[k] L) {d : ℕ}
    (hσ : IsCyclicAlgebra σ d) :
    ∃ e : GroupScheme.affinePoints W A ≃* (Fin d → G.affinePoints A),
      ∀ y i, e (GroupScheme.affinePointsTarget W (act σ).asIso.hom A y) i =
        e y (finRotate d i) := by
  obtain ⟨w, hw⟩ := hσ.exists_splitCoordinates_baseChange K
  let f := (Algebra.TensorProduct.comm k L K).trans (w.restrictScalars k)
  let p (i : Fin d) : L ⊗[k] K →ₐ[k] K :=
    (Pi.evalAlgHom k (fun _ : Fin d => K) i).comp f.toAlgHom
  have hp (i : Fin d) : (p i).comp (TensorGaloisPoint.coefficientConjugate k L K σ) =
      p (finRotate d i) := by
    refine AlgHom.ext fun x => ?_
    change w (Algebra.TensorProduct.comm k L K (TensorGaloisPoint.coefficientConjugate k L K σ x)) i = _
    rw [tensor_comm_conjugate, hw]
    rfl
  let e₀ := AffineWeil.unitGroundPointsEquiv k L G A
  let e₁ : G.affinePoints (CommAlgCat.of k (L ⊗[k] K)) ≃*
      G.affinePoints (CommAlgCat.of k (Fin d → K)) :=
    (G.points.mapIso ((algSpec (CommRingCat.of k)).mapIso (CommAlgCat.isoMk f).op).op).groupIsoToMulEquiv
  let e := (e₀.trans e₁).trans (G.affinePointsPiEquiv (fun _ : Fin d => A))
  have he (y : GroupScheme.affinePoints W A) (i : Fin d) :
      e y i = G.affinePointMap (CommAlgCat.ofHom (p i)) (e₀ y) := by
    change G.affinePointMap (CommAlgCat.ofHom (Pi.evalAlgHom k (fun _ : Fin d => K) i))
      (G.affinePointMap (CommAlgCat.ofHom f.toAlgHom) (e₀ y)) = _
    rw [← MonoidHom.comp_apply, ← affinePointMap_comp]
    rfl
  refine ⟨e, fun y i => ?_⟩
  rw [he, he, unitGaloisAut_hom]
  unfold e₀
  rw [AffineWeil.unitGaloisAction_groundPoints]
  change G.affinePointMap (CommAlgCat.ofHom (p i)) (G.affinePointMap
    (CommAlgCat.ofHom (TensorGaloisPoint.coefficientConjugate k L K σ)) (e₀ y)) = _
  rw [← MonoidHom.comp_apply, ← affinePointMap_comp, ← hp]
  rfl

variable {G}
local notation "Q" => CommAlgCat.of k (AlgebraicClosure K)
local notation "lift" => geometricPointMap (k := k) (F := K)

/-- The rational points with stable norm matching a common target all belong
to the same geometric twisted conjugacy class. -/
theorem exists_geometricTwistedConj_of_similitudeStableNorm
    {σ : L ≃ₐ[k] L} {d : ℕ} (hσ : IsCyclicAlgebra σ d)
    {g : G.affinePoints A} {a b : GroupScheme.affinePoints W A}
    (ha : IsSimilitudeStableNorm J (act σ) d g a)
    (hb : IsSimilitudeStableNorm J (act σ) d g b) :
    ∃ c, twistedConj (GroupScheme.affinePointsTarget W (act σ).asIso.hom Q) c (lift W a) =
      lift W b := by
  obtain ⟨e, he⟩ := exists_cyclicWeilCoordinates (K := AlgebraicClosure K) G σ hσ
  let θ := GroupScheme.affinePointsTarget W (act σ).asIso.hom A
  let τ := GroupScheme.affinePointsTarget W (act σ).asIso.hom Q
  have hn := map_similitudeOrderedNorm θ τ (lift W) (geometricPointMap_target (act σ).asIso.hom) d
  apply exists_twistedConj_of_cyclicCoordinates hσ.pos τ e he
  rw [← hn, ← hn]
  exact IsTwistedConjugate.trans ha (IsTwistedConjugate.symm hb)

end Langlands.BaseChange.Unitary
