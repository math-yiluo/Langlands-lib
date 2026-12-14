import Langlands.BaseChange.Unitary.SimilitudeInfiniteConjugacy
import Langlands.BaseChange.Unitary.SimilitudeDefiniteConjugacyProof
import Langlands.BaseChange.Unitary.SimilitudeRealCyclicChartProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedStableConjugator
import Langlands.BaseChange.CyclicProductQuotient
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.Global.InfiniteAdelicGroupProduct
import Langlands.Global.AdelicGroupProductNaturality

/-! # Simultaneous conjugation at the real places -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory NumberField
open _root_.Algebra
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Shimura
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.GroupScheme Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

section Cyclic

open Fin.NatCast

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  [IsTopologicalGroup X]

private theorem conjugation_equiv {x b : X} (u : X) (hu : u⁻¹ * x * u = b) :
    ∃ e : twistedCentralizer (MonoidHom.id X) x ≃ₜ* twistedCentralizer (MonoidHom.id X) b,
      ∀ z, (e z).val = u⁻¹ * z.val * u := by
  subst b
  exact ⟨Langlands.TraceFormula.twistedCentralizerConj (MonoidHom.id X) u x, fun _ => rfl⟩

omit [TopologicalSpace Y] in
private theorem iterate_conj (σ : Y →* Y) (y z : Y) (hz : σ z = y⁻¹ * z * y) (r : ℕ) :
    (σ^[r]) z = (similitudeOrderedNorm σ r y)⁻¹ * z * similitudeOrderedNorm σ r y := by
  induction r with
  | zero => simp [similitudeOrderedNorm]
  | succ r ih =>
    have he : similitudeOrderedNorm σ (r + 1) y = y * σ (similitudeOrderedNorm σ r y) := by
      simp only [similitudeOrderedNorm, List.range_succ_eq_map, map_list_prod, List.map_cons,
        List.prod_cons, List.map_map, Function.comp_def, Function.iterate_zero_apply,
        Function.iterate_succ_apply']
    rw [Function.iterate_succ_apply', ih, map_mul, map_mul, map_inv, hz, he]
    group

private theorem simultaneous_conjugation {l : ℕ} (hl : 0 < l)
    (κ : Y ≃ₜ* (Fin l → X)) (σ : Y →* Y) (j : X →* Y)
    (hrot : ∀ y i, κ (σ y) i = κ y (finRotate l i)) (hj : ∀ x i, κ (j x) i = x)
    (x : X) (y : Y) (hN : κ (similitudeOrderedNorm σ l y) ⟨0, hl⟩ = (List.ofFn (κ y)).prod)
    (hx : IsConj (j x) (similitudeOrderedNorm σ l y)) :
    ∃ (c : Y) (e : twistedCentralizer (MonoidHom.id X) x ≃ₜ* twistedCentralizer σ y),
      c⁻¹ * j x * c = similitudeOrderedNorm σ l y ∧
      ∀ z : twistedCentralizer (MonoidHom.id X) x, c⁻¹ * j z.val * c = (e z).val := by
  cases l with
  | zero => exact (Nat.not_lt_zero _ hl).elim
  | succ m =>
    let N := similitudeOrderedNorm σ (m + 1) y
    have hi (r : ℕ) (i : Fin (m + 1)) (z : Y) :
        κ ((σ^[r]) z) i = κ z (i + (r : Fin (m + 1))) := by
      induction r generalizing i with
      | zero => simp
      | succ r ih =>
        rw [Function.iterate_succ_apply', hrot, ih, finRotate_apply, Nat.cast_succ]
        rw [add_right_comm i 1 _, add_assoc]
    have hper : (σ^[m + 1]) y = y := by
      apply κ.injective
      funext i
      rw [hi, Fin.natCast_self, add_zero]
    have hstep : σ N = y⁻¹ * N * y := by
      have h : y * σ N = N * y := by
        calc
          _ = similitudeOrderedNorm σ (m + 1 + 1) y := by
            simp only [N, similitudeOrderedNorm, List.range_succ_eq_map, map_mul, map_list_prod,
              List.map_cons, List.prod_cons, List.map_map, Function.comp_def,
              Function.iterate_zero_apply, Function.iterate_succ_apply']
          _ = N * y := by
            unfold N similitudeOrderedNorm
            rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
              List.prod_singleton, hper]
      rw [mul_assoc, ← h, inv_mul_cancel_left]
    have hshift (z : Y) (i : Fin m) : κ (σ z) i.castSucc = κ z i.succ := by
      rw [hrot, show finRotate (m + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    have hwrap (z : Y) : κ (σ z) (Fin.last m) = (MonoidHom.id X) (κ z 0) := by
      rw [hrot, finRotate_last]; rfl
    let p := cyclicProductCentralizerEquiv κ σ (MonoidHom.id X) hshift hwrap y
    obtain ⟨w, hw⟩ := isConj_iff.mp hx
    let u := (κ w 0)⁻¹
    have hu : u⁻¹ * x * u = κ N 0 := by
      have h := congrArg (fun z => κ z 0) hw
      simpa only [u, inv_inv, map_mul, Pi.mul_apply, hj, map_inv, Pi.inv_apply] using h
    obtain ⟨e, he⟩ := conjugation_equiv u (hu.trans hN)
    let c := κ.symm (fun i => u * κ (similitudeOrderedNorm σ i.val y) 0)
    have hc (z : Y) (b : X) (hz : σ z = y⁻¹ * z * y) (hb : u⁻¹ * b * u = κ z 0) :
        c⁻¹ * j b * c = z := by
      apply κ.injective
      funext i
      have h := congrArg (fun a => κ a 0) (iterate_conj σ y z hz i.val)
      simp only [hi, zero_add, Fin.cast_val_eq_self, map_mul, Pi.mul_apply,
        map_inv, Pi.inv_apply, ← hb] at h
      refine Eq.trans ?_ h.symm
      simp only [c, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, hj,
        ContinuousMulEquiv.apply_symm_apply, mul_inv_rev, mul_assoc]
    refine ⟨c, e.trans p.symm, hc N x hstep hu, fun z => hc (p.symm (e z)).val z.val ?_ ?_⟩
    · let v := p.symm (e z)
      have hv : v.val⁻¹ * y * σ v.val = y := v.property
      change σ v.val = y⁻¹ * v.val * y
      exact mul_left_cancel (a := v.val⁻¹ * y) (hv.trans (by group))
    · exact (he z).symm.trans (congrArg Subtype.val (p.apply_symm_apply (e z)).symm)

end Cyclic

section Places

variable {k : Type} [Field k] [NumberField k]

private theorem conjugacy_at_infinity (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine J.X.left] (x y : AdelicGroupPoints k J)
    (h : ∀ v : NumberField.InfinitePlace k, IsConj (atPlace k J (.inl v) x) (atPlace k J (.inl v) y)) :
    IsConj (infinite k J x) (infinite k J y) := by
  let E := InfiniteAdelicGroupPoints.completions k J
  have he (z : AdelicGroupPoints k J) (v : NumberField.InfinitePlace k) :
      E (infinite k J z) v = atPlace k J (.inl v) z := by
    apply J.affinePointEvaluation_injective
    funext a
    change J.affinePointEvaluation (CommAlgCat.of k v.Completion)
      (InfiniteAdelicGroupPoints.atPlace k J v (infinite k J z)) a =
      J.affinePointEvaluation (placeCompletion k (.inl v)) (atPlace k J (.inl v) z) a
    rw [InfiniteAdelicGroupPoints.atPlace_evaluation, atPlace_evaluation]
    change J.affinePointEvaluation (CommAlgCat.of k (InfiniteAdeleRing k))
      (J.affinePointMap (CommAlgCat.ofHom (AlgHom.fst k (InfiniteAdeleRing k)
        (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k))) z) a v = _
    rw [J.affinePointEvaluation_map]
    rfl
  have hw (v : Langlands.Global.InfinitePlace k) :
      IsConj (E (infinite k J x) v) (E (infinite k J y) v) := by
    rw [he, he]
    exact h v
  choose c hc using fun v => isConj_iff.mp (hw v)
  refine isConj_iff.mpr ⟨E.symm c, E.injective ?_⟩
  rw [map_mul, map_mul, map_inv, E.apply_symm_apply]
  funext v
  exact hc v

private theorem reflect_points {X Y : Type} [Group X] [Group Y] (e : X ≃* Y)
    {x y : X} (h : IsConj (e x) (e y)) : IsConj x y := by
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    e.symm.toMonoidHom.map_isConj h

end Places
section Global

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "I" => NumberField.InfinitePlace k
local notation "X" => InfiniteAdelicGroupPoints k G
local notation "Y" => InfiniteAdelicGroupPoints k H
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "j" => GroupScheme.affinePointsTarget G (AffineWeil.unit k L G) A
local notation "θ" => GroupScheme.affinePointsTarget H (unitGaloisAut k L G D.generator).asIso.hom A
private def realCompletionEquiv (v : I) :
    letI : Algebra k ℝ := (v.embedding_of_isReal (IsTotallyReal.isReal v)).toAlgebra
    v.Completion ≃ₐ[k] ℝ := by
  let hv := IsTotallyReal.isReal v
  letI : Algebra k ℝ := (v.embedding_of_isReal hv).toAlgebra
  refine { NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv with
    commutes' := fun r => ?_ }
  exact NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe hv
    ((WithAbs.equiv v.1).symm r)

local notation "s" => D.involution.involution
local notation "τ" => unitGaloisAut k L G D.generator
local notation "J" => AffineWeil.unit k L G
local notation "Θ" => GroupScheme.affinePointsTarget H (τ).asIso.hom (CommAlgCat.of k (Adeles k))

private theorem ordinary_real (v : I) (x y : InfinitePlaceGroupPoints k G v)
    (h : SimilitudeStablyConjugate (k := k) (F := v.Completion) x y) :
    IsConj x y := by
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  let : Infinite v.Completion := Infinite.of_injective _ (algebraMap k v.Completion).injective
  let r := v.embedding_of_isReal (IsTotallyReal.isReal v)
  let : Algebra k ℝ := r.toAlgebra
  obtain ⟨e, he⟩ := (D.definite r).2
  obtain ⟨hm, hu⟩ := ordinaryCoordinates_of_stablyConjugate D.basis s h
  apply reflect_points (affinePointsEquiv D.basis s (CommAlgCat.of k v.Completion))
  exact similitudeDefiniteConjugacy s D.rank_pos e he
    ((realCompletionEquiv v).trans (AlgEquiv.funUnique k Unit ℝ).symm) _ _ hm hu

private theorem upper_real (v : I) (x y : InfinitePlaceGroupPoints k H v)
    (h : SimilitudeStablyConjugate (k := k) (F := v.Completion) x y) :
    IsConj x y := by
  let : FiniteDimensional k B := Module.Finite.of_basis D.basis
  let : Infinite v.Completion := Infinite.of_injective _ (algebraMap k v.Completion).injective
  let r := v.embedding_of_isReal (IsTotallyReal.isReal v)
  let : Algebra k ℝ := r.toAlgebra
  obtain ⟨e, he⟩ := (D.definite r).2
  obtain ⟨hm, hu⟩ := upperGramPoints_of_stablyConjugate D.basis s L h
  let a : L ⊗[k] v.Completion ≃ₐ[k] (Fin l → ℝ) :=
    ((Algebra.TensorProduct.comm k L v.Completion).trans
      ((D.realSplit v).choose.restrictScalars k)).trans
      (AlgEquiv.piCongrRight fun _ : Fin l => realCompletionEquiv v)
  apply reflect_points (upperGramPoints D.basis s L v.Completion)
  exact similitudeDefiniteConjugacy s D.rank_pos e he a _ _ hm hu

/-- Assemble the definite real conjugators and recover the same conjugator
on the full twisted centralizer by cyclic projection. -/
theorem similitudeInfiniteConjugacy : SimilitudeInfiniteConjugacy D := by
  intro g
  dsimp only
  constructor
  · intro z hz
    exact conjugacy_at_infinity G _ _ (fun v => ordinary_real D v _ _ (hz.1 v))
  intro y hy a
  obtain ⟨κ, hrot, hj, hprod, hN⟩ := similitudeRealCyclicChart D a
  refine simultaneous_conjugation D.cyclic.pos κ θ j hrot hj _ _
    ((hN _).trans (hprod _).symm) ?_
  have he : infinite k H (similitudeOrderedNorm Θ l y) =
      similitudeOrderedNorm θ l (infinite k H y) :=
    similitudeOrderedNorm_map (infinite k H).toMonoidHom (T := Θ) (S := θ)
      (infinite_map' (τ).asIso.hom) l y
  rw [← he, ← infinite_map']
  apply conjugacy_at_infinity
  intro v
  have hn : atPlace k H (.inl v) (similitudeOrderedNorm Θ l y) =
      similitudeOrderedNorm ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inl v))) l
        (atPlace k H (.inl v) y) :=
    similitudeOrderedNorm_map (atPlace k H (.inl v)).toMonoidHom (T := Θ)
      (S := (H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inl v)))
      (atPlace_map k H (τ).asIso.hom (.inl v)) l y
  rw [atPlace_map, hn]
  exact upper_real D v _ _ (IsTwistedConjugate.symm (hy.1 v))

end Global

end Langlands.BaseChange.Unitary
