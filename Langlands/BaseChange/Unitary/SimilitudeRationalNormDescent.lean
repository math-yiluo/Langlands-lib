import Langlands.BaseChange.Unitary.SimilitudeRationalClasses
import Langlands.BaseChange.Unitary.SimilitudeStableConjugacyDescent
import Langlands.BaseChange.Unitary.SimilitudeStableRegularityProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedCentralizerDescentProof
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingProof
import Langlands.Algebra.CentralSimple.SelfCentralizingSubfieldFinrank
import Langlands.Algebra.CentralSimple.UnitaryPoints
import Langlands.Algebra.CentralSimple.UnitaryRegularSplit
import Langlands.Algebra.CentralSimple.UnitaryTraceWittEmbeddingProof
import Langlands.Algebra.DivisionFieldEmbeddingsProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.Reductive.AffineWeilChartCombination
import Langlands.Shimura.Unitary.ComplexMatrixSplitting
import Langlands.Shimura.Unitary.GaloisPoints
import Langlands.Shimura.Unitary.SimilitudeLieAlgebra

/-! # The descended norm algebra for a rational similitude -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory NumberField
open _root_.Algebra
open Langlands.BaseChange Langlands.Global Langlands.GroupScheme Langlands.Shimura
open Langlands.Global.AdelicGroupPoints
open Langlands.Shimura.AlgebraInvolution
open Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

section TensorAction

variable {k L B : Type} [Field k] [Field L] [Algebra k L] [Ring B] [Algebra k B]
  (σ : L ≃ₐ[k] L)

private abbrev tensorGenerator : L ⊗[k] B ≃ₐ[k] L ⊗[k] B :=
  Algebra.TensorProduct.congr σ (AlgEquiv.refl : B ≃ₐ[k] B)

private theorem tensorGenerator_pow_tmul (m : ℕ) (x : L) (b : B) :
    ((tensorGenerator (B := B) σ) ^ m) (x ⊗ₜ[k] b) = (σ ^ m) x ⊗ₜ[k] b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, pow_succ' σ, AlgEquiv.mul_apply]
    rfl

private theorem tensorGenerator_pow_eq_one {l : ℕ} (hσ : IsCyclicAlgebra σ l) :
    (tensorGenerator (B := B) σ) ^ l = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext'
  intro r b
  change ((tensorGenerator (B := B) σ) ^ l) (r ⊗ₜ[k] b) = r ⊗ₜ[k] b
  rw [tensorGenerator_pow_tmul, hσ.pow_eq_one, AlgEquiv.one_apply]

private theorem tensorGenerator_smul (r : L) (x : L ⊗[k] B) :
    tensorGenerator σ (r • x) = σ r • tensorGenerator σ x := by
  simp only [Algebra.smul_def, _root_.map_mul]
  rfl

private theorem adjointFixed_isUnit {C : Type} [Ring C] [Algebra k C] (β : C ≃ₐ[k] C)
    {x : adjointFixedAlgebra β} (hx : IsUnit x.val) : IsUnit x := by
  obtain ⟨u, hu⟩ := hx
  have h : Units.map β.toMonoidHom u = u := Units.ext (by
    change β u.val = u.val
    rw [hu]
    exact x.property)
  let v : adjointFixedAlgebra β := ⟨(u⁻¹ : Cˣ).val, by
    change β (u⁻¹ : Cˣ).val = (u⁻¹ : Cˣ).val
    exact congrArg Units.val ((map_inv (Units.map β.toMonoidHom) u).trans (congrArg Inv.inv h))⟩
  refine ⟨⟨x, v, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
  · change x.val * (u⁻¹ : Cˣ).val = 1
    rw [← hu, u.mul_inv]
  · change (u⁻¹ : Cˣ).val * x.val = 1
    rw [← hu, u.inv_mul]

end TensorAction

section UnitaryCommutativity

variable {k C : Type} [Field k] [DivisionRing C] [CharZero C] [Algebra k C]
  (s : AlgebraInvolution k C)

private theorem skew_unitary_cayley (x : C) (hx : s x = -x) :
    ∃ c : s.unitary, ∀ b : C, Commute b (c.val : C) → Commute b x := by
  have hp : 1 + x ≠ 0 := by
    intro h
    have hm : 1 - x = 0 := by
      simpa only [s.apply_add, s.apply_one, hx, s.apply_zero, sub_eq_add_neg] using congrArg s h
    have ht : (1 + x) + (1 - x) = (2 : C) := by rw [← one_add_one_eq_two]; abel
    exact two_ne_zero (ht.symm.trans (by rw [h, hm, add_zero]))
  let u := Units.mk0 (1 + x) hp
  let v := s.units u
  let c := u * v⁻¹
  have hv : (v : C) = 1 - x := by
    change s (1 + x) = _
    rw [s.apply_add, s.apply_one, hx, sub_eq_add_neg]
  have huv : Commute u v := by
    apply Commute.units_of_val
    change Commute (1 + x) (v : C)
    rw [hv]
    exact (Commute.one_right _).sub_right ((Commute.one_left _).add_left (Commute.refl x))
  have hc : c ∈ s.unitary := by
    change c = s.units c⁻¹
    simp only [c, mul_inv_rev, inv_inv, v, s.units_mul, s.units_inv, s.units_units]
    exact huv.inv_right.eq
  refine ⟨⟨c, hc⟩, fun b hb => ?_⟩
  have hf : (c : C) + 1 = (2 : C) * ((v : C)⁻¹) := by
    conv_lhs => rw [← v.mul_inv]
    change (u : C) * ((v⁻¹ : Cˣ) : C) + (v : C) * ((v⁻¹ : Cˣ) : C) = _
    rw [← add_mul, Units.val_inv_eq_inv_val, hv, show (u : C) = 1 + x from rfl,
      ← one_add_one_eq_two]
    congr 1
    abel
  have h2 : Commute b (2 : C) := by
    rw [← one_add_one_eq_two]
    exact (Commute.one_right b).add_right (Commute.one_right b)
  have h := h2.inv_right₀.mul_right (hf ▸ hb.add_right (Commute.one_right b))
  rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at h
  have h' := (Commute.inv_right_iff₀.mp h)
  rw [hv] at h'
  simpa only [sub_sub_cancel] using (Commute.one_right b).sub_right h'

private theorem commute_of_unitary_commute
    (q : C) (hq : q ≠ 0) (hcentral : ∀ x : C, Commute q x) (hskew : s q = -q)
    (h : ∀ u v : s.unitary, Commute (u.val : C) (v.val : C)) (x y : C) :
    Commute x y := by
  have hs (a b : C) (ha : s a = -a) (hb : s b = -b) : Commute a b := by
    obtain ⟨u, hu⟩ := skew_unitary_cayley s a ha
    obtain ⟨v, hv⟩ := skew_unitary_cayley s b hb
    exact hv a (hu (v.val : C) (h u v).symm).symm
  have hminus (z : C) : s (z - s z) = -(z - s z) := by
    rw [map_sub]
    exact (congrArg (s z - ·) (s.involutive z)).trans (neg_sub _ _).symm
  have hplus (z : C) : s (q * (z + s z)) = -(q * (z + s z)) := by
    rw [s.apply_mul, s.apply_add, s.apply_apply, hskew, mul_neg, add_comm (s z),
      ← (hcentral (z + s z)).eq]
  have extend (a b : C) (hm : Commute (a - s a) b) (hp : Commute (q * (a + s a)) b) :
      Commute a b := by
    have hz := (hcentral b).inv_left₀.mul_left hp
    rw [← mul_assoc, inv_mul_cancel₀ hq, one_mul] at hz
    have ht : (a - s a) + (a + s a) = (2 : C) * a := by rw [two_mul]; abel
    have htwo : Commute (2 : C) b := by
      rw [← one_add_one_eq_two]
      exact (Commute.one_left b).add_left (Commute.one_left b)
    have hc := htwo.inv_left₀.mul_left (ht ▸ hm.add_left hz)
    rwa [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at hc
  have hskew_right (a b : C) (hb : s b = -b) : Commute a b :=
    extend a b (hs _ _ (hminus a) hb) (hs _ _ (hplus a) hb)
  exact (extend y x (hskew_right x _ (hminus y)).symm (hskew_right x _ (hplus y)).symm).symm

end UnitaryCommutativity

section LocalRegularity

variable {k : Type} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G} {v : Langlands.Global.FinitePlace k}
  {elliptic : Bool}

local notation "F" => FiniteCompletion k v

private theorem regularAt_centralizingPoints_commute
    {g : G.affinePoints (CommAlgCat.of k F)} (hg : IsSimilitudeRegularAt i v elliptic g)
    {R : Type} [CommRing R] [Algebra k R] [Algebra F R] [IsScalarTower k F R]
    {x z : G.affinePoints (CommAlgCat.of k R)}
    (hx : Commute x (G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)) g))
    (hz : Commute z (G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)) g)) :
    Commute x z := by
  obtain ⟨_, T, t, ⟨_, _, htest⟩, _⟩ := hg
  let e := affinePointsBaseChangeMulEquiv k F R G
  let d := affinePointsBaseChangeMulEquiv k F F G
  let a := GroupScheme.affinePointsTarget T.toGrp t (CommAlgCat.of F R)
  have h := affinePointsBaseChangeMulEquiv_naturality k F F R G (Algebra.ofId F R) g
  change ((GroupScheme.baseChange (Spec.algebraMap k F)).obj G).affinePointMap
    (CommAlgCat.ofHom (Algebra.ofId F R)) (d g) =
      e (G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)) g) at h
  have hr : a.range = Subgroup.centralizer
      {e (G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)) g)} := by
    rw [← h, ← twistedCentralizer_id]
    exact htest (CommAlgCat.of F R)
  have hmem (u : G.affinePoints (CommAlgCat.of k R))
      (hu : Commute u (G.affinePointMap (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)) g)) :
      e u ∈ a.range := by
    rw [hr, Subgroup.mem_centralizer_singleton_iff]
    exact (hu.map e).eq
  obtain ⟨x', hx'⟩ := hmem x hx
  obtain ⟨z', hz'⟩ := hmem z hz
  apply e.injective
  rw [_root_.map_mul, _root_.map_mul, ← hx', ← hz']
  exact ((Commute.all x' z').map a).eq

end LocalRegularity

section Descent

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "τ" => tensorGenerator (B := B) D.generator
local notation "A" => L ⊗[k] B
local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "Frob" => unitGaloisAut k L G D.generator
local notation "T[" R "]" => CommAlgCat.of k R
local notation "Nₕ[" y "]" =>
  similitudeOrderedNorm ((H).affinePointsTarget (Frob).asIso.hom (T[k])) l y

set_option maxRecDepth 2000 in
private theorem rationalOrderedNorm_centralizingPoints_commute
    (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y))
    {x z : RationalGroupPoints k H} (hx : Commute x Nₕ[y]) (hz : Commute z Nₕ[y]) :
    Commute x z := by
  let F := FiniteCompletion k D.v₁
  let E := AlgebraicClosure F
  let a := CommAlgCat.ofHom (Algebra.ofId k F)
  let b := CommAlgCat.ofHom (IsScalarTower.toAlgHom k F E)
  let j := AffineWeil.unit k L G
  let e := AffineWeil.unitGroundPointsEquiv k L G (T[E])
  have hloc (u : RationalGroupPoints k H) :
      atPlace k H (.inr D.v₁) (rationalNormOne k H u).val = (H).affinePointMap a u := by
    change ((H).affinePointMap (CommAlgCat.ofHom (adeleProjection k (.inr D.v₁)))).comp
      ((H).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (Adeles k)))) u = _
    rw [← affinePointMap_comp]
    congr 2
  obtain ⟨g, hg, hy⟩ := hy
  rw [hloc] at hy
  change IsSimilitudeStableNorm (F := F) j Frob l g ((H).affinePointMap a y) at hy
  let θ := (H).affinePointsTarget (Frob).asIso.hom (T[k])
  let θF := (H).affinePointsTarget (Frob).asIso.hom (T[F])
  have hn : (H).affinePointMap a Nₕ[y] =
      similitudeOrderedNorm θF l ((H).affinePointMap a y) := by
    have hθ : Function.Semiconj ((H).affinePointMap a) θ θF :=
      fun u => DFunLike.congr_fun ((H).affinePointsTarget_naturality (Frob).asIso.hom a) u
    change (H).affinePointMap a (similitudeOrderedNorm θ l y) = _
    rw [similitudeOrderedNorm, similitudeOrderedNorm, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => (hθ.iterate_right i) y)
  obtain ⟨c, _, hc⟩ := hy
  change c⁻¹ * (H).affinePointMap b
      (similitudeOrderedNorm θF l ((H).affinePointMap a y)) * c =
    (H).affinePointMap b ((G).affinePointsTarget j (T[F]) g) at hc
  rw [← hn] at hc
  have hj : (H).affinePointMap b ((G).affinePointsTarget j (T[F]) g) =
      (G).affinePointsTarget j (T[E]) ((G).affinePointMap b g) :=
    DFunLike.congr_fun ((G).affinePointsTarget_naturality j b) g
  rw [hj] at hc
  let t : F →ₐ[k] L ⊗[k] E :=
    Algebra.TensorProduct.includeRight.comp (IsScalarTower.toAlgHom k F E)
  let : Algebra F (L ⊗[k] E) := t.toRingHom.toAlgebra
  let : IsScalarTower k F (L ⊗[k] E) := IsScalarTower.of_algebraMap_eq
    fun r => (t.commutes r).symm
  let f := (MulAut.conj (e c)⁻¹).toMonoidHom.comp
    (e.toMonoidHom.comp (((H).affinePointMap b).comp ((H).affinePointMap a)))
  have hf : f Nₕ[y] = (G).affinePointMap
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k F (L ⊗[k] E))) g := by
    have h := congrArg e hc
    rw [_root_.map_mul, _root_.map_mul, map_inv] at h
    change (e c)⁻¹ * e ((H).affinePointMap b ((H).affinePointMap a Nₕ[y])) *
      ((e c)⁻¹)⁻¹ = _
    rw [inv_inv, h, AffineWeil.unitGroundPointsEquiv_unit]
    change ((G).affinePointMap (CommAlgCat.ofHom
      (Algebra.TensorProduct.includeRight : E →ₐ[k] L ⊗[k] E))).comp
        ((G).affinePointMap b) g = _
    rw [← affinePointMap_comp]
    rfl
  have hb (R S : Type) [Field R] [Field S] [Algebra k R] [Algebra k S]
      (u : R →ₐ[k] S) : Function.Injective ((H).affinePointMap (CommAlgCat.ofHom u)) := by
    intro r r' h
    apply (H).affinePointEvaluation_injective
    funext w
    apply u.injective
    have hw := congrArg (fun p => (H).affinePointEvaluation (T[S]) p w) h
    change (H).affinePointEvaluation (T[S])
      ((H).affinePointMap (CommAlgCat.ofHom u) r) w =
      (H).affinePointEvaluation (T[S]) ((H).affinePointMap (CommAlgCat.ofHom u) r') w at hw
    rw [GroupScheme.affinePointEvaluation_map, GroupScheme.affinePointEvaluation_map] at hw
    exact hw
  have hi : Function.Injective f :=
    (MulAut.conj (e c)⁻¹).injective.comp (e.injective.comp
      ((hb F E (IsScalarTower.toAlgHom k F E)).comp (hb k F (Algebra.ofId k F))))
  have hx' := hx.map f
  have hz' := hz.map f
  rw [hf] at hx' hz'
  apply hi
  rw [_root_.map_mul, _root_.map_mul]
  exact (regularAt_centralizingPoints_commute hg hx' hz').eq

private abbrev rationalTensorCoefficients : L ⊗[k] k →ₐ[k] L :=
  (Algebra.TensorProduct.rid k L L).toAlgHom.restrictScalars k

private def rationalUpperPoint : RationalGroupPoints k H ≃* (G).affinePoints (T[L]) :=
  (AffineWeil.unitGroundPointsEquiv k L G (T[k])).trans
    (AffineWeil.ChartCombination.affinePointsAlgEquiv G (CommAlgCat.isoMk
      ((Algebra.TensorProduct.rid k L L).restrictScalars k)))

private theorem rationalUpperPoint_twist (y : RationalGroupPoints k H) :
    rationalUpperPoint D ((H).affinePointsTarget (Frob).asIso.hom (T[k]) y) =
      (G).affinePointMap (CommAlgCat.ofHom D.generator.toAlgHom) (rationalUpperPoint D y) := by
  let e := AffineWeil.unitGroundPointsEquiv k L G (T[k])
  let f := rationalTensorCoefficients (k := k) (L := L)
  change Lie.affineMap G f
      (e ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G D.generator) (T[k]) y)) =
    Lie.affineMap G D.generator.toAlgHom (Lie.affineMap G f (e y))
  rw [AffineWeil.unitGaloisAction_groundPoints]
  change Lie.affineMap G f
      (Lie.affineMap G (TensorGaloisPoint.coefficientConjugate k L k D.generator) (e y)) = _
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have hf : f.comp (TensorGaloisPoint.coefficientConjugate k L k D.generator) =
      D.generator.toAlgHom.comp f := by
    apply Algebra.TensorProduct.ext'
    intro r a
    change (Algebra.TensorProduct.rid k L L) (D.generator r ⊗ₜ[k] a) =
      D.generator ((Algebra.TensorProduct.rid k L L) (r ⊗ₜ[k] a))
    simp [Algebra.smul_def]
  rw [hf]

private def rationalUpperCoordinates :
    RationalGroupPoints k H ≃* ((s).baseChange L).similitudes :=
  (rationalUpperPoint D).trans (SchemeModel.affinePointsEquiv D.basis s (T[L]))

private def rationalUpperUnit : RationalGroupPoints k H →* Aˣ :=
  ((s).baseChange L).underlyingUnit.comp (rationalUpperCoordinates D).toMonoidHom

private theorem rationalUpperUnit_twist (y : RationalGroupPoints k H) :
    rationalUpperUnit D ((H).affinePointsTarget (Frob).asIso.hom (T[k]) y) =
      Units.mapEquiv (τ).toMulEquiv (rationalUpperUnit D y) := by
  change ((s).baseChange L).underlyingUnit
    (SchemeModel.affinePointsEquiv D.basis s (T[L])
      (rationalUpperPoint D ((H).affinePointsTarget (Frob).asIso.hom (T[k]) y))) = _
  rw [rationalUpperPoint_twist]
  have h := SchemeModel.affinePointsEquiv_coefficientAut s D.basis D.generator (rationalUpperPoint D y)
  change SchemeModel.affinePointsEquiv D.basis s (T[L])
      ((G).affinePointMap (CommAlgCat.ofHom D.generator.toAlgHom) (rationalUpperPoint D y)) =
    (s).coefficientAut D.generator (rationalUpperCoordinates D y) at h
  rw [h]
  exact Units.ext ((s).coefficientAut_underlying D.generator (rationalUpperCoordinates D y))

private theorem rationalUpperUnit_orderedNorm (y : RationalGroupPoints k H) :
    rationalUpperUnit D
      (similitudeOrderedNorm ((H).affinePointsTarget (Frob).asIso.hom (T[k])) l y) =
        orderedNorm (Units.mapEquiv (τ).toMulEquiv) l (rationalUpperUnit D y) := by
  have h := rationalUpperUnit_twist D
  have hIter (i : ℕ) :
      rationalUpperUnit D (((H).affinePointsTarget (Frob).asIso.hom (T[k]))^[i] y) =
        ((Units.mapEquiv (τ).toMulEquiv) ^ i) (rationalUpperUnit D y) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', h, ih, pow_succ' (Units.mapEquiv (τ).toMulEquiv),
        MulAut.mul_apply]
  rw [similitudeOrderedNorm, orderedNorm, map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ => hIter i)

private theorem rationalOrderedNorm_descent (y : Aˣ) :
    let α := cyclicTwistedAdjoint τ y
    let N := orderedNorm (Units.mapEquiv (τ).toMulEquiv) l y
    α N.val = N.val ∧
      ∃ e : L ⊗[k] adjointFixedAlgebra α ≃ₐ[L] Subalgebra.centralizer L {N.val},
        ∀ r x, (e (r ⊗ₜ[k] x)).val = r • (x : A) :=
  cyclicTwistedCentralizerDescent k L A D.generator l D.cyclic τ
    (tensorGenerator_pow_eq_one D.generator D.cyclic) (tensorGenerator_smul D.generator) y

local notation "α[" y "]" => cyclicTwistedAdjoint τ (rationalUpperUnit D y)
local notation "P[" y "]" => adjointFixedAlgebra (α[y])

private theorem rationalAdjoint_comm_involution (y : RationalGroupPoints k H) (x : A) :
    (s).baseChange L (α[y] x) = α[y] ((s).baseChange L x) := by
  change (s).baseChange L ((rationalUpperUnit D y).val * τ x *
      (rationalUpperUnit D y)⁻¹.val) =
    (rationalUpperUnit D y).val * τ ((s).baseChange L x) * (rationalUpperUnit D y)⁻¹.val
  have ht : (s).baseChange L (τ x) = τ ((s).baseChange L x) :=
    ((s).changeCoefficients_involution D.generator.toAlgHom x).symm
  exact (((s).baseChange L).apply_conj_of_mem_similitudes (rationalUpperCoordinates D y)
    (τ x)).trans (by rw [ht]; rfl)

private def rationalFixedInvolution (y : RationalGroupPoints k H) :
    AlgebraInvolution k (P[y]) where
  linear :=
    { toFun := fun x => ⟨(s).baseChange L x.val, by
        change α[y] ((s).baseChange L x.val) = (s).baseChange L x.val
        rw [← rationalAdjoint_comm_involution, show α[y] x.val = x.val from x.property]⟩
      map_add' := fun x z => Subtype.ext (((s).baseChange L).apply_add x.val z.val)
      map_smul' := fun r x => Subtype.ext
        ((((s).baseChange L).linear.restrictScalars k).map_smul r x.val) }
  map_one := Subtype.ext ((s).baseChange L).apply_one
  map_mul := fun x z => Subtype.ext (((s).baseChange L).apply_mul x.val z.val)
  involutive := fun x => Subtype.ext (((s).baseChange L).apply_apply x.val)

private theorem rationalFixed_isUnitOrEqZero (y : RationalGroupPoints k H) (x : P[y]) :
    IsUnit x ∨ x = 0 := by
  by_cases hx : x = 0
  · exact Or.inr hx
  · exact Or.inl (adjointFixed_isUnit (α[y])
      (D.divisionAfterExtension x.val (fun h => hx (Subtype.ext h))))

private abbrev tensorCM : M →ₐ[k] A :=
  (Algebra.TensorProduct.includeRight : B →ₐ[k] A).comp (IsScalarTower.toAlgHom k M B)

omit [NumberField k] [IsTotallyReal k] [NumberField M] [IsTotallyComplex M]
  [IsQuadraticExtension k M] [NumberField L] [FiniteDimensional k L] in
private theorem tensorCM_commute (m : M) (x : A) : Commute (tensorCM m) x := by
  refine TensorProduct.inductionOn (motive := fun z : A => Commute (tensorCM m) z) x
    (fun r b => ?_) (fun _ _ hx hz => hx.add_right hz)
  change ((1 : L) ⊗ₜ[k] algebraMap M B m) * (r ⊗ₜ[k] b) =
      (r ⊗ₜ[k] b) * ((1 : L) ⊗ₜ[k] algebraMap M B m)
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, Algebra.commutes]

private def rationalFixedCM (y : RationalGroupPoints k H) : M →ₐ[k] (P[y]) :=
  tensorCM.codRestrict _ fun m => by
    change (rationalUpperUnit D y).val * τ (tensorCM m) * (rationalUpperUnit D y)⁻¹.val =
      tensorCM m
    have h : τ (tensorCM (k := k) (L := L) (B := B) m) = tensorCM m := by
      change D.generator 1 ⊗ₜ[k] algebraMap M B m = (1 : L) ⊗ₜ[k] algebraMap M B m
      rw [_root_.map_one D.generator]
    rw [h, ← (tensorCM_commute m (rationalUpperUnit D y).val).eq, mul_assoc,
      Units.mul_inv, mul_one]

private theorem rationalFixedInvolution_cm (y : RationalGroupPoints k H) (m : M) :
    rationalFixedInvolution D y (rationalFixedCM D y m) =
      rationalFixedCM D y (cmConjugation k M m) := by
  apply Subtype.ext
  change (s).baseChange L ((1 : L) ⊗ₜ[k] algebraMap M B m) =
    (1 : L) ⊗ₜ[k] algebraMap M B (cmConjugation k M m)
  rw [baseChange_tmul, D.involution.onCenter]

private theorem rationalFixed_commutes_orderedNorm (y : RationalGroupPoints k H) (x : P[y]) :
    Commute (rationalUpperUnit D Nₕ[y] : A) x.val := by
  obtain ⟨_, e, he⟩ := rationalOrderedNorm_descent D (rationalUpperUnit D y)
  have mem := (e ((1 : L) ⊗ₜ[k] x)).property
  have hv := he 1 x
  rw [one_smul] at hv
  rw [Subalgebra.mem_centralizer_iff] at mem
  rw [rationalUpperUnit_orderedNorm]
  exact (hv ▸ mem _ (Set.mem_singleton _))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rationalFixed_mul_comm (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y))
    (x z : P[y]) : x * z = z * x := by
  let : IsSimpleRing B := D.simple
  let : DivisionRing (P[y]) := DivisionRing.ofIsUnitOrEqZero (rationalFixed_isUnitOrEqZero D y)
  let : CharZero (P[y]) := charZero_of_injective_algebraMap (algebraMap k (P[y])).injective
  let r := rationalFixedInvolution D y
  let mP := rationalFixedCM D y
  obtain ⟨m, hm⟩ : ∃ m : M, cmConjugation k M m ≠ m := by
    by_contra! h
    exact cmConjugation_ne_one k M (AlgEquiv.ext h)
  let q := mP (m - cmConjugation k M m)
  have hq : q ≠ 0 := fun h =>
    (sub_ne_zero.mpr hm.symm) (mP.injective (h.trans (_root_.map_zero mP).symm))
  have hqc (a : P[y]) : Commute q a :=
    Subtype.ext (tensorCM_commute (m - cmConjugation k M m) a.val).eq
  have hqs : r q = -q := by
    rw [show r q = mP (cmConjugation k M (m - cmConjugation k M m)) from
      rationalFixedInvolution_cm D y _, map_sub, cmConjugation_involutive k M, ← neg_sub, map_neg]
  refine (commute_of_unitary_commute r q hq hqc hqs (fun u v => ?_) x z).eq
  let f : (P[y])ˣ →* Aˣ := Units.map (adjointFixedAlgebra (α[y])).val.toMonoidHom
  let incl (u : r.unitary) : ((s).baseChange L).similitudes := ((s).baseChange L).unitaryInclusion
    ⟨f u.val, (((s).baseChange L).mem_unitary_iff _).mpr
      (congrArg Subtype.val ((r.mem_unitary_iff _).mp u.property))⟩
  let p (u : r.unitary) := (rationalUpperCoordinates D).symm (incl u)
  have hp (u : r.unitary) : rationalUpperUnit D (p u) = f u.val := by
    change ((s).baseChange L).underlyingUnit
      ((rationalUpperCoordinates D) ((rationalUpperCoordinates D).symm (incl u))) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hi : Function.Injective (rationalUpperUnit D) :=
    (((s).baseChange L).underlyingUnit_injective (algebraMap L A).injective).comp
      (rationalUpperCoordinates D).injective
  have hcen (u : r.unitary) : Commute (p u) Nₕ[y] := by
    apply hi
    rw [_root_.map_mul, _root_.map_mul, hp]
    apply Units.ext
    exact (rationalFixed_commutes_orderedNorm D y u.val.val).symm.eq
  have huv := (rationalOrderedNorm_centralizingPoints_commute D y hy (hcen u) (hcen v)).map
    (rationalUpperUnit D)
  rw [hp, hp] at huv
  exact Subtype.ext (congrArg Units.val huv.eq)

@[instance_reducible]
private def rationalFixedField (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) : Field (P[y]) := by
  let : IsSimpleRing B := D.simple
  exact { DivisionRing.ofIsUnitOrEqZero (rationalFixed_isUnitOrEqZero D y) with
    mul_comm := rationalFixed_mul_comm D y hy }

@[instance_reducible]
private def rationalFixedCMAlgebra (y : RationalGroupPoints k H) : Algebra M (P[y]) :=
  (rationalFixedCM D y).toRingHom.toAlgebra' fun m z =>
    Subtype.ext (tensorCM_commute m z.val).eq

private theorem rationalFixedCMTower (y : RationalGroupPoints k H) :
    letI := rationalFixedCMAlgebra D y
    IsScalarTower k M (P[y]) :=
  letI := rationalFixedCMAlgebra D y
  IsScalarTower.of_algebraMap_eq fun r => ((rationalFixedCM D y).commutes r).symm

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 2000 in
private theorem rationalFixed_finrank (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) :
    letI := rationalFixedCMAlgebra D y
    Module.finrank M (P[y]) = n := by
  let : Field (P[y]) := rationalFixedField D y hy
  let : Algebra M (P[y]) := rationalFixedCMAlgebra D y
  let : IsScalarTower k M (P[y]) := rationalFixedCMTower D y
  let : IsSimpleRing B := D.simple
  let : Algebra.IsCentral M B := D.central
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : FiniteDimensional k M := .of_finrank_pos (by
    rw [Algebra.IsQuadraticExtension.finrank_eq_two k M]
    decide)
  let E := M ⊗[k] L
  let : Field E := ((Algebra.TensorProduct.comm k L M).toMulEquiv.isField_congr.mp D.cmDisjoint).toField
  let B' := E ⊗[M] B
  let e := Langlands.CentralSimple.UnitaryPoints.tensorEquiv k M B L
  let : Algebra.IsCentral E B' := Langlands.CentralSimple.isCentral_baseChange M B E
  let : DivisionRing B' := DivisionRing.ofIsUnitOrEqZero fun z => by
    by_cases hz : z = 0
    · exact Or.inr hz
    · have h := D.divisionAfterExtension (e.symm z) (fun h => hz (e.symm.injective
        (h.trans (_root_.map_zero e.symm).symm)))
      have hu : IsUnit (e (e.symm z)) := h.map e.toMonoidHom
      rw [e.apply_symm_apply] at hu
      exact Or.inl hu
  let N := (rationalUpperUnit D Nₕ[y] : A)
  let C := Subalgebra.centralizer L {N}
  let C' := Subalgebra.centralizer E {e N}
  have hC (z : A) : z ∈ C ↔ Commute N z := by
    simp only [C, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rfl
  have hC' (z : B') : z ∈ C' ↔ Commute (e N) z := by
    simp only [C', Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    rfl
  let eC : C.restrictScalars k ≃ₐ[k] C'.restrictScalars k := AlgEquiv.ofBijective
    ((e.toAlgHom.comp (C.restrictScalars k).val).codRestrict _ fun z =>
      (hC' _).mpr (((hC _).mp z.property).map e))
    ⟨fun x z h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun z =>
      ⟨⟨e.symm z.val, (hC _).mpr (by
        have h := ((hC' _).mp z.property).map e.symm
        rw [AlgEquiv.symm_apply_apply] at h
        exact h)⟩, Subtype.ext (e.apply_symm_apply z.val)⟩⟩
  obtain ⟨_, d, _⟩ := rationalOrderedNorm_descent D (rationalUpperUnit D y)
  have hN : C = Subalgebra.centralizer L
      {(orderedNorm (Units.mapEquiv (τ).toMulEquiv) l (rationalUpperUnit D y)).val} := by
    change Subalgebra.centralizer L {N} = _
    rw [show N = _ from congrArg Units.val (rationalUpperUnit_orderedNorm D y)]
  let dL := d.trans (Subalgebra.equivOfEq _ _ hN.symm)
  let eP : L ⊗[k] (P[y]) ≃ₐ[k] C'.restrictScalars k :=
    (dL.restrictScalars k).trans eC
  let : Field C' :=
    { DivisionRing.ofIsUnitOrEqZero (fun z => by
        by_cases hz : z = 0
        · exact Or.inr hz
        · let w : C' := ⟨z.val⁻¹, (hC' _).mpr (((hC' _).mp z.property).inv_right₀)⟩
          have hz' : z.val ≠ 0 := fun h => hz (Subtype.ext h)
          let u : C'ˣ := ⟨z, w, Subtype.ext (mul_inv_cancel₀ hz'),
            Subtype.ext (inv_mul_cancel₀ hz')⟩
          exact Or.inl u.isUnit) with
      mul_comm := fun x z => by
        let x' : C'.restrictScalars k := x
        let z' : C'.restrictScalars k := z
        show x' * z' = z' * x'
        apply eP.symm.injective
        rw [_root_.map_mul eP.symm x' z', _root_.map_mul eP.symm z' x']
        exact mul_comm (eP.symm x') (eP.symm z') }
  have hB' : Module.finrank E B' = n ^ 2 := (Module.finrank_baseChange (R := E)).trans D.degree
  have hC'n : Module.finrank E C' = n := by
    apply Nat.pow_left_injective (n := 2) (by decide)
    change Module.finrank E C' ^ 2 = n ^ 2
    rw [← hB']
    apply Langlands.CentralSimple.finrank_sq_of_centralizer_le C'.val
    intro z hz
    exact ⟨⟨z, (hC' z).mpr (hz ⟨e N, (hC' _).mpr (Commute.refl _)⟩)⟩, rfl⟩
  change Module.finrank M (P[y]) = n
  have h : Module.finrank k (L ⊗[k] (P[y])) = Module.finrank k C' :=
    eP.toLinearEquiv.finrank_eq
  have hrE : Module.finrank k E = Module.finrank k M * Module.finrank k L :=
    Module.finrank_tensorProduct
  rw [Module.finrank_tensorProduct, ← Module.finrank_mul_finrank k M (P[y]),
    ← Module.finrank_mul_finrank k E C', hC'n, hrE] at h
  have hrL : 0 < Module.finrank k L := Module.finrank_pos
  have hrM : 0 < Module.finrank k M := Module.finrank_pos
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hrL hrM)
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)

private def asFirstKind {C : Type} [Ring C] [Algebra k C] (a : AlgebraInvolution k C) :
    Langlands.GroupScheme.Quaternionic.FirstKindInvolution k C :=
  ⟨a.linear, a.map_one, a.map_mul, a.involutive⟩

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 2000 in
private theorem rationalFixed_embeddingOfCoefficient (y : RationalGroupPoints k H)
    {R : Type} [Field R] [Algebra k R] (emb : L →ₐ[k] R) :
    letI := rationalFixedCMAlgebra D y
    ∃ f : R ⊗[k] (P[y]) →ₐ[R] R ⊗[k] B,
      Function.Injective f ∧
      (∀ m : M, f ((1 : R) ⊗ₜ[k] algebraMap M (P[y]) m) =
        (1 : R) ⊗ₜ[k] algebraMap M B m) ∧
      ∀ x, f ((asFirstKind (rationalFixedInvolution D y)).baseChange R x) =
        (asFirstKind s).baseChange R (f x) := by
  let : Algebra M (P[y]) := rationalFixedCMAlgebra D y
  let : Algebra L R := emb.toRingHom.toAlgebra
  let : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq fun r => (emb.commutes r).symm
  let P := P[y]
  obtain ⟨_, e, he⟩ := rationalOrderedNorm_descent D (rationalUpperUnit D y)
  let iL : L ⊗[k] P →ₐ[L] A := (Subalgebra.val _).comp e.toAlgHom
  let iR : R ⊗[L] (L ⊗[k] P) →ₐ[R] R ⊗[L] A :=
    Algebra.TensorProduct.map (AlgHom.id R R) iL
  have hiR : Function.Injective iR :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : R →ₗ[L] R) iL.toLinearMap
      Function.injective_id (Subtype.val_injective.comp e.injective)
  let rL : L →ₐ[k] R ⊗[k] B := ((Algebra.ofId R (R ⊗[k] B)).restrictScalars k).comp emb
  let rB : B →ₐ[k] R ⊗[k] B := Algebra.TensorProduct.includeRight
  let ev : A →ₐ[k] R ⊗[k] B :=
    Algebra.TensorProduct.lift rL rB fun r b => Algebra.commutes (emb r) (rB b)
  have hev (r : L) (b : B) : ev (r ⊗ₜ[k] b) = emb r ⊗ₜ[k] b := by
    change (emb r ⊗ₜ[k] (1 : B)) * ((1 : R) ⊗ₜ[k] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  let f : R ⊗[k] P →ₐ[R] R ⊗[k] B := Algebra.TensorProduct.lift
    (Algebra.ofId R (R ⊗[k] B)) (ev.comp P.val) fun r z => Algebra.commutes r (ev z.val)
  have hf (r : R) (z : P) : f (r ⊗ₜ[k] z) = r • ev z.val := by
    exact (Algebra.smul_def r (ev z.val)).symm
  let cP := TensorProduct.AlgebraTensorModule.cancelBaseChange k L R R P
  let cB := TensorProduct.AlgebraTensorModule.cancelBaseChange k L R R B
  have hc (r : R) (z : A) : cB (r ⊗ₜ[L] z) = r • ev z := by
    induction z using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [cB, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, hev,
        TensorProduct.smul_tmul']
      change (emb a * r) ⊗ₜ[k] b = (r * emb a) ⊗ₜ[k] b
      rw [mul_comm (emb a) r]
    | add z w hz hw => rw [TensorProduct.tmul_add, _root_.map_add, hz, hw, _root_.map_add, smul_add]
  have hfc : ∀ x, f x = cB (iR (cP.symm x)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r z =>
      simp only [hf, cP, TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul]
      change r • ev z.val = cB (r ⊗ₜ[L] (e ((1 : L) ⊗ₜ[k] z)).val)
      rw [he, one_smul, hc]
    | add z w hz hw => simp only [_root_.map_add, hz, hw]
  refine ⟨f, fun x z h => cP.symm.injective (hiR (cB.injective
    ((hfc x).symm.trans (h.trans (hfc z))))), ?_, ?_⟩
  · intro m
    rw [hf, one_smul]
    change ev ((1 : L) ⊗ₜ[k] algebraMap M B m) = _
    rw [hev, _root_.map_one]
  · have hs (z : A) : ev ((s).baseChange L z) = (asFirstKind s).baseChange R (ev z) := by
      induction z using TensorProduct.inductionOn with
      | tmul a b => rw [baseChange_tmul, hev, hev,
          Langlands.GroupScheme.Quaternionic.FirstKindInvolution.baseChange_tmul]; rfl
      | add z w hz hw => rw [apply_add, _root_.map_add, hz, hw, _root_.map_add,
          Langlands.GroupScheme.Quaternionic.FirstKindInvolution.map_add]
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r z =>
      rw [Langlands.GroupScheme.Quaternionic.FirstKindInvolution.baseChange_tmul, hf, hf]
      change r • ev ((s).baseChange L z.val) = _
      rw [hs]
      exact ((asFirstKind s).baseChange R).toLinearMap.map_smul r _
        |>.symm
    | add z w hz hw =>
      rw [Langlands.GroupScheme.Quaternionic.FirstKindInvolution.map_add, _root_.map_add,
        hz, hw, _root_.map_add, Langlands.GroupScheme.Quaternionic.FirstKindInvolution.map_add]

open Langlands.CentralSimple Langlands.Shimura.FiniteUnitary in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 2000 in
private theorem rationalFixed_embeddingAtQuasiSplit (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y))
    (v : Global.FinitePlace k) (hv : IsQuasiSplitAt D.involution n v) :
    letI := rationalFixedCMAlgebra D y
    ∃ f : FiniteCompletion k v ⊗[k] (P[y]) →ₐ[FiniteCompletion k v]
        FiniteCompletion k v ⊗[k] B,
      Function.Injective f ∧
      (∀ m : M, f ((1 : FiniteCompletion k v) ⊗ₜ[k] algebraMap M (P[y]) m) =
        (1 : FiniteCompletion k v) ⊗ₜ[k] algebraMap M B m) ∧
      ∀ x, f ((asFirstKind (rationalFixedInvolution D y)).baseChange (FiniteCompletion k v) x) =
        (asFirstKind s).baseChange (FiniteCompletion k v) (f x) := by
  classical
  let R := FiniteCompletion k v
  let P := P[y]
  let : Field P := rationalFixedField D y hy
  let : Algebra M P := rationalFixedCMAlgebra D y
  let : IsScalarTower k M P := rationalFixedCMTower D y
  have hP : Module.finrank M P = n := rationalFixed_finrank D y hy
  let : FiniteDimensional M P := .of_finrank_pos (by rw [hP]; exact D.rank_pos)
  let c := cmConjugation k M
  let c₀ := UnitaryTraceForm.involutionOfAlgEquiv c (cmConjugation_involutive k M)
  let cR := localConjugation k M v
  let σ := asFirstKind (rationalFixedInvolution D y)
  have htrace := unitaryTraceWittEmbedding k M P c (cmConjugation_involutive k M) σ
    (cmConjugation_ne_one k M) (rationalFixedInvolution_cm D y)
  change ∃ ρ : P →ₐ[M] Matrix (Fin (Module.finrank M P)) (Fin (Module.finrank M P)) M,
    Function.Injective ρ ∧
    ∀ x, ρ (σ x) = maxWittAdjoint c₀ (Module.finrank M P) (ρ x) at htrace
  rw [hP] at htrace
  obtain ⟨ρ, hρinj, hρ⟩ := htrace
  obtain ⟨e, heC, heσ⟩ := hv
  let cmScalar : M →ₐ[k] R ⊗[k] M := Algebra.TensorProduct.includeRight
  let coeffMap : Matrix (Fin n) (Fin n) M →ₐ[k] Matrix (Fin n) (Fin n) (R ⊗[k] M) :=
    cmScalar.mapMatrix
  have hμT (X : Matrix (Fin n) (Fin n) M) :
      coeffMap (matrixTranspose c₀ n X) = matrixTranspose cR n (coeffMap X) := by
    apply Matrix.ext
    intro i j
    exact (localConjugation_tmul k M v 1 (X j i)).symm
  have hμJ : coeffMap (maxWittGram M n) = maxWittGram (LocalCenter k M v) n := by
    apply Matrix.ext
    intro i j
    change cmScalar (if i.rev = j then 1 else 0) = (if i.rev = j then 1 else 0)
    split_ifs <;> simp only [_root_.map_one, _root_.map_zero]
  have hμadj (X : Matrix (Fin n) (Fin n) M) :
      coeffMap (maxWittAdjoint c₀ n X) = maxWittAdjoint cR n (coeffMap X) := by
    simp only [maxWittAdjoint_formula, _root_.map_mul, hμJ, hμT]
  let t := Algebra.TensorProduct.map (AlgHom.id R R) (ρ.restrictScalars k)
  let u := ComplexMatrix.tensorAlgEquiv k R M n
  let g := u.toAlgHom.comp t
  have ht : Function.Injective t :=
    TensorProduct.map_injective_of_flat_flat (LinearMap.id : R →ₗ[k] R)
      (ρ.restrictScalars k).toLinearMap Function.injective_id hρinj
  have hg (r : R) (x : P) : g (r ⊗ₜ[k] x) = r • coeffMap (ρ x) := by
    apply Matrix.ext
    intro i j
    change (r ⊗ₜ[k] ρ x i j) = r • ((1 : R) ⊗ₜ[k] ρ x i j)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  let f := e.symm.toAlgHom.comp g
  refine ⟨f, e.symm.injective.comp (u.injective.comp ht), ?_, ?_⟩
  · intro m
    apply e.injective
    change e (e.symm (g (1 ⊗ₜ[k] algebraMap M P m))) = e (1 ⊗ₜ[k] algebraMap M B m)
    rw [e.apply_symm_apply, hg, one_smul, AlgHom.commutes,
      ← localCenterMap_tmul k M B v, heC]
    apply Matrix.ext
    intro i j
    change cmScalar ((algebraMap M (Matrix (Fin n) (Fin n) M) m) i j) =
      (Matrix.scalar (Fin n) (cmScalar m)) i j
    rw [Matrix.algebraMap_matrix_apply]
    by_cases h : i = j <;> simp [Matrix.scalar, Matrix.diagonal, h]
  · have hga (x : R ⊗[k] P) :
        g (σ.baseChange R x) = maxWittAdjoint cR n (g x) := by
      induction x using TensorProduct.inductionOn with
      | tmul r x =>
        rw [Langlands.GroupScheme.Quaternionic.FirstKindInvolution.baseChange_tmul,
          hg, hg, AlgebraInvolution.apply_smul, hρ, hμadj]
      | add x z hx hz =>
        rw [Langlands.GroupScheme.Quaternionic.FirstKindInvolution.map_add,
          _root_.map_add, hx, hz, _root_.map_add, AlgebraInvolution.apply_add]
    intro x
    apply e.injective
    change e (e.symm (g (σ.baseChange R x))) = e (localInvolution D.involution v (e.symm (g x)))
    rw [e.apply_symm_apply, heσ, e.apply_symm_apply, hga]

private theorem nonempty_coefficientHom_of_cyclicShiftSplit {R : Type} [Field R] [Algebra k R]
    (h : IsCyclicShiftSplit k L R D.generator l) : Nonempty (L →ₐ[k] R) := by
  obtain ⟨e, _⟩ := h
  let i : Fin l := ⟨0, D.cyclic.pos⟩
  exact ⟨((Pi.evalAlgHom R (fun _ : Fin l => R) i).restrictScalars k).comp
    ((e.restrictScalars k).toAlgHom.comp Algebra.TensorProduct.includeRight)⟩

open Langlands.CentralSimple Langlands.GroupScheme.SU3Root Langlands.Shimura.FiniteUnitary in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 2000 in
private theorem rationalFixed_globalEmbedding (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) :
    letI := rationalFixedCMAlgebra D y
    ∃ f : P[y] →ₐ[M] B, ∀ x, f (rationalFixedInvolution D y x) = s (f x) := by
  classical
  let P := P[y]
  let : Field P := rationalFixedField D y hy
  let : Algebra M P := rationalFixedCMAlgebra D y
  let : IsScalarTower k M P := rationalFixedCMTower D y
  let : IsSimpleRing B := D.simple
  let : Algebra.IsCentral M B := D.central
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  have hP : Module.finrank M P = n := rationalFixed_finrank D y hy
  let : FiniteDimensional M P := .of_finrank_pos (by rw [hP]; exact D.rank_pos)
  have hc : cmConjugation k M = conjugation k M :=
    conjugation_unique k M _ (cmConjugation_ne_one k M)
  have hσ (m : M) : asFirstKind (rationalFixedInvolution D y) (algebraMap M P m) =
      algebraMap M P (conjugation k M m) := by
    rw [← hc]
    exact rationalFixedInvolution_cm D y m
  have hs (m : M) : asFirstKind s (algebraMap M B m) =
      algebraMap M B (conjugation k M m) := by
    rw [← hc]
    exact D.involution.onCenter m
  obtain ⟨f, hf⟩ := numberFieldUnitaryEmbedding k M B P (asFirstKind s)
    (asFirstKind (rationalFixedInvolution D y)) hs hσ (D.degree.trans (congrArg (· ^ 2) hP).symm)
    (fun v => by
      cases v with
      | inl v =>
        obtain ⟨emb⟩ := nonempty_coefficientHom_of_cyclicShiftSplit D (D.realSplit v)
        exact rationalFixed_embeddingOfCoefficient D y (R := v.Completion) emb
      | inr v =>
        by_cases hv : IsQuasiSplitAt D.involution n v
        · exact rationalFixed_embeddingAtQuasiSplit D y hy v hv
        · obtain ⟨emb⟩ :=
            nonempty_coefficientHom_of_cyclicShiftSplit D (D.splitAtInnerPlaces v hv)
          exact rationalFixed_embeddingOfCoefficient D y (R := FiniteCompletion k v) emb)
  exact ⟨f, hf⟩

open Langlands.CentralSimple.UnitaryPoints in
omit [NumberField k] [IsTotallyReal k] [NumberField M] [IsTotallyComplex M]
  [IsQuadraticExtension k M] [NumberField L] [FiniteDimensional k L] in
set_option backward.isDefEq.respectTransparency true in
private theorem tensorEquiv_center_tmul {C : Type} [Ring C] [Algebra k C] [Algebra M C]
    [IsScalarTower k M C] (r : L) (m : M) :
    tensorEquiv k M C L (r ⊗ₜ[k] algebraMap M C m) =
      algebraMap (M ⊗[k] L) ((M ⊗[k] L) ⊗[M] C) (m ⊗ₜ[k] r) := by
  rw [tensorEquiv_tmul, Algebra.algebraMap_eq_smul_one m]
  change ((1 : M) ⊗ₜ[k] r) ⊗ₜ[M] (m • (1 : C)) = (m ⊗ₜ[k] r) ⊗ₜ[M] (1 : C)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  change ((m • (1 : M)) ⊗ₜ[k] r) ⊗ₜ[M] (1 : C) = _
  rw [smul_eq_mul, mul_one]

open Langlands.CentralSimple Langlands.CentralSimple.UnitaryPoints in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxRecDepth 2000 in
private theorem rationalFixed_embeddingConjugate (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) :
    letI := rationalFixedCMAlgebra D y
    ∀ f : P[y] →ₐ[M] B, ∃ u : Aˣ, ∀ x : P[y],
      x.val = (u : A) * ((1 : L) ⊗ₜ[k] f x) * ((u⁻¹ : Aˣ) : A) := by
  let P := P[y]
  let : Field P := rationalFixedField D y hy
  let : Algebra M P := rationalFixedCMAlgebra D y
  let : IsScalarTower k M P := rationalFixedCMTower D y
  let : IsSimpleRing B := D.simple
  let : Algebra.IsCentral M B := D.central
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  have hP : Module.finrank M P = n := rationalFixed_finrank D y hy
  let : FiniteDimensional M P := .of_finrank_pos (by rw [hP]; exact D.rank_pos)
  intro f
  let E := M ⊗[k] L
  let : Field E := ((Algebra.TensorProduct.comm k L M).toMulEquiv.isField_congr.mp D.cmDisjoint).toField
  let EB := E ⊗[M] B
  let EP := E ⊗[M] P
  let eB := tensorEquiv k M B L
  let eP := tensorEquiv k M P L
  let : Algebra.IsCentral E EB := isCentral_baseChange M B E
  let : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun z => by
    by_cases hz : z = 0
    · exact Or.inr hz
    · exact Or.inl (D.divisionAfterExtension z hz)
  let : DivisionRing EB := DivisionRing.ofIsUnitOrEqZero fun z => by
    by_cases hz : z = 0
    · exact Or.inr hz
    · have h := D.divisionAfterExtension (eB.symm z) (fun h => hz (eB.symm.injective
        (h.trans (_root_.map_zero eB.symm).symm)))
      have hu : IsUnit (eB (eB.symm z)) := h.map eB.toMonoidHom
      rw [eB.apply_symm_apply] at hu
      exact Or.inl hu
  obtain ⟨_, d, hd⟩ := rationalOrderedNorm_descent D (rationalUpperUnit D y)
  let iL : L ⊗[k] P →ₐ[L] A := (Subalgebra.val _).comp d.toAlgHom
  let : IsDomain (L ⊗[k] P) :=
    Function.Injective.isDomain iL (Subtype.val_injective.comp d.injective)
  let : Field EP :=
    (eP.toMulEquiv.isField_congr.mp
      (Algebra.TensorProduct.isField_of_isAlgebraic k L P
        (Or.inl (inferInstance : Algebra.IsAlgebraic k L)))).toField
  let i₀ := eB.toAlgHom.comp ((iL.restrictScalars k).comp eP.symm.toAlgHom)
  have hi (r : L) (x : P) : i₀ (eP (r ⊗ₜ[k] x)) = eB (r • x.val) := by
    change eB (iL (eP.symm (eP (r ⊗ₜ[k] x)))) = _
    rw [eP.symm_apply_apply]
    exact congrArg eB (hd r x)
  have hiadd (x z : EP) : i₀ (x + z) = i₀ x + i₀ z := i₀.toLinearMap.map_add x z
  have hiC (a : E) : i₀ (algebraMap E EP a) = algebraMap E EB a := by
    induction a using TensorProduct.inductionOn with
    | tmul m r =>
      rw [← tensorEquiv_center_tmul (C := P), hi, ← tensorEquiv_center_tmul (C := B)]
      congr 1
      change r • ((1 : L) ⊗ₜ[k] algebraMap M B m) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add a b ha hb =>
      rw [map_add (algebraMap E EP), hiadd, ha, hb, map_add (algebraMap E EB)]
  let i : EP →ₐ[E] EB := { i₀.toRingHom with commutes' := hiC }
  let j := Algebra.TensorProduct.map (AlgHom.id E E) f
  obtain ⟨u, hu⟩ := Langlands.CentralDivision.fieldEmbeddingsConjugate E EB EP i j
  refine ⟨Units.map eB.symm.toMonoidHom u, fun x => ?_⟩
  apply eB.injective
  let z := eP ((1 : L) ⊗ₜ[k] x)
  have hiz : i z = eB x.val := (hi 1 x).trans (congrArg eB (one_smul L x.val))
  have hjz : j z = eB ((1 : L) ⊗ₜ[k] f x) := rfl
  rw [← hiz, hu z, hjz, _root_.map_mul, _root_.map_mul]
  change _ = eB (eB.symm u.val) * eB ((1 : L) ⊗ₜ[k] f x) * eB (eB.symm (u⁻¹ : EBˣ).val)
  rw [eB.apply_symm_apply, eB.apply_symm_apply]

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rationalFixed_orderedNormData (y : RationalGroupPoints k H) :
    ∃ (x : P[y]) (c : kˣ), IsUnit x ∧ x.val = (rationalUpperUnit D Nₕ[y] : A) ∧
      x * rationalFixedInvolution D y x = algebraMap k (P[y]) (c : k) ∧
      algebraMap k L (c : k) =
        ((s).baseChange L).multiplier (rationalUpperCoordinates D Nₕ[y]) := by
  let : IsSimpleRing B := D.simple
  let a := rationalUpperCoordinates D Nₕ[y]
  let N := ((s).baseChange L).underlyingUnit a
  let m := ((s).baseChange L).multiplier a
  have hN : α[y] (N : A) = N := by
    change α[y] (rationalUpperUnit D Nₕ[y] : A) = (rationalUpperUnit D Nₕ[y] : A)
    rw [rationalUpperUnit_orderedNorm]
    exact (rationalOrderedNorm_descent D (rationalUpperUnit D y)).1
  let x : P[y] := ⟨N.val, hN⟩
  have hs : (N : A) * (s).baseChange L (N : A) = algebraMap L A (m : L) :=
    (((s).baseChange L).mem_similitudes_iff a.val).mp a.property
  have hfixed : α[y] (algebraMap L A (m : L)) = algebraMap L A (m : L) := by
    rw [← hs, _root_.map_mul, ← rationalAdjoint_comm_involution, hN]
  have hτ (r : L) : τ (algebraMap L A r) = algebraMap L A (D.generator r) := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      tensorGenerator_smul, _root_.map_one]
  have hm : D.generator (m : L) = m := by
    apply (algebraMap L A).injective
    change (rationalUpperUnit D y).val * τ (algebraMap L A (m : L)) *
      (rationalUpperUnit D y)⁻¹.val = _ at hfixed
    rw [hτ, ← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one] at hfixed
    exact hfixed
  obtain ⟨c, hc⟩ := D.cyclic.2.2.2.2 _ hm
  have hc₀ : c ≠ 0 := by
    intro hc₀
    apply m.ne_zero
    rw [← hc, hc₀, _root_.map_zero]
  refine ⟨x, Units.mk0 c hc₀, adjointFixed_isUnit (α[y]) N.isUnit, rfl, ?_, hc⟩
  apply Subtype.ext
  change (N : A) * (s).baseChange L (N : A) = algebraMap k A c
  rw [hs, ← hc, ← IsScalarTower.algebraMap_apply]

section CentralIdempotent

variable {R C : Type} [CommRing R] [Ring C] [Algebra R C]

private def alongIdempotent (e x y : C) : C := e * x + (1 - e) * y

private theorem alongIdempotent_mul (e : C) (he : e * e = e) (hc : ∀ a : C, Commute e a)
    (x y z w : C) :
    alongIdempotent e x y * alongIdempotent e z w = alongIdempotent e (x * z) (y * w) := by
  have h₀ : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have h₁ : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have h₂ : (1 - e) * (1 - e) = 1 - e := by rw [sub_mul, one_mul, h₀, sub_zero]
  have hc' (a : C) : Commute (1 - e) a := (Commute.one_left _).sub_left (hc a)
  unfold alongIdempotent
  rw [add_mul, mul_add, mul_add, (hc x).symm.mul_mul_mul_comm,
    (hc' x).symm.mul_mul_mul_comm, (hc y).symm.mul_mul_mul_comm,
    (hc' y).symm.mul_mul_mul_comm, he, h₀, h₁, h₂, zero_mul, zero_mul, add_zero, zero_add]

private theorem alongIdempotent_one (e : C) : alongIdempotent e 1 1 = 1 := by
  simp [alongIdempotent]

private theorem unitary_conjugator_of_central_idempotent (a : AlgebraInvolution R C)
    (e : C) (he : e * e = e) (hc : ∀ z : C, Commute e z) (hσe : a e = 1 - e)
    (x y u : Cˣ) (m : Rˣ) (hx : (x, m) ∈ a.similitudes) (hy : (y, m) ∈ a.similitudes)
    (hu : x = u * y * u⁻¹) :
    ∃ d : a.unitary, x = d.val * y * d.val⁻¹ := by
  let v := a.inverseUnits u
  have hx' : x = scalarUnits m * a.inverseUnits x := hx
  have hy' : y = scalarUnits m * a.inverseUnits y := hy
  have hv : x * v = v * y := by
    have h := congrArg (fun z => a.inverseUnits z) hu
    change a.inverseUnits x = a.inverseUnits (u * y * u⁻¹) at h
    rw [_root_.map_mul, _root_.map_mul, map_inv] at h
    change a.inverseUnits x = v * a.inverseUnits y * v⁻¹ at h
    calc
      x * v = (scalarUnits m * (v * a.inverseUnits y * v⁻¹)) * v := by rw [← h, ← hx']
      _ = v * (scalarUnits m * a.inverseUnits y) := by
        rw [mul_assoc (scalarUnits m), mul_assoc (v * a.inverseUnits y),
          inv_mul_cancel, mul_one, ← mul_assoc, (scalarUnits_commute m v).eq, mul_assoc]
      _ = v * y := by rw [← hy']
  have hu' : x * u = u * y := by rw [hu, mul_assoc (u * y), inv_mul_cancel, mul_one]
  let val := alongIdempotent e (u : C) (v : C)
  let inv := alongIdempotent e ((u⁻¹ : Cˣ) : C) ((v⁻¹ : Cˣ) : C)
  have hvi : val * inv = 1 := by
    change alongIdempotent e (u : C) (v : C) *
      alongIdempotent e ((u⁻¹ : Cˣ) : C) ((v⁻¹ : Cˣ) : C) = _
    rw [alongIdempotent_mul e he hc, Units.mul_inv, Units.mul_inv, alongIdempotent_one]
  have hiv : inv * val = 1 := by
    change alongIdempotent e ((u⁻¹ : Cˣ) : C) ((v⁻¹ : Cˣ) : C) *
      alongIdempotent e (u : C) (v : C) = _
    rw [alongIdempotent_mul e he hc, Units.inv_mul, Units.inv_mul, alongIdempotent_one]
  let d : Cˣ := ⟨val, inv, hvi, hiv⟩
  have hd : a val = inv := by
    have h₁ : a (1 - e) = e := by
      rw [map_sub]
      change a 1 - a e = _
      rw [a.apply_one, hσe, sub_sub_cancel]
    have h₂ : a (u : C) = ((v⁻¹ : Cˣ) : C) := by
      change (a.units u : C) = (((a.units u⁻¹)⁻¹ : Cˣ) : C)
      rw [a.units_inv, inv_inv]
    have h₃ : a (v : C) = ((u⁻¹ : Cˣ) : C) := by
      change a (a (u⁻¹ : Cˣ).val) = _
      rw [a.apply_apply]
    change a (e * (u : C) + (1 - e) * (v : C)) =
      e * ((u⁻¹ : Cˣ) : C) + (1 - e) * ((v⁻¹ : Cˣ) : C)
    rw [a.apply_add, a.apply_mul, a.apply_mul, hσe, h₁, h₂, h₃,
      ((Commute.one_left _).sub_left (hc _)).eq.symm, (hc _).eq.symm, add_comm]
  have hdu : d ∈ a.unitary := by
    apply (a.mem_unitary_iff d).2
    change val * a val = 1
    rw [hd]
    exact hvi
  refine ⟨⟨d, hdu⟩, ?_⟩
  apply eq_mul_inv_of_mul_eq
  apply Units.ext
  have hc' : Commute (1 - e) (x : C) := (Commute.one_left _).sub_left (hc x)
  change (x : C) * (e * (u : C) + (1 - e) * (v : C)) =
    (e * (u : C) + (1 - e) * (v : C)) * y
  rw [mul_add, add_mul, ← mul_assoc, (hc x).eq.symm, mul_assoc,
    ← mul_assoc (x : C), hc'.eq.symm, mul_assoc,
    ← Units.val_mul, ← Units.val_mul, hu', hv]
  simp only [Units.val_mul, mul_assoc]

end CentralIdempotent

open Langlands.CentralSimple.UnitaryPoints Langlands.GroupScheme.SU3Root in
set_option backward.isDefEq.respectTransparency true in
private theorem exists_geometricCentralIdempotent (R : Type) [Field R] [Algebra k R]
    [IsAlgClosed R] :
    ∃ e : (L ⊗[k] R) ⊗[k] B, e * e = e ∧
      (∀ a, Commute e a) ∧ (s).baseChange (L ⊗[k] R) e = 1 - e := by
  let emb : M →ₐ[k] R := IsAlgClosed.lift
  let : Algebra M R := emb.toRingHom.toAlgebra
  let : IsScalarTower k M R := IsScalarTower.of_algebraMap_eq fun r => (emb.commutes r).symm
  obtain ⟨z, hz₁, hz₂⟩ := splitProj_surjective (F := k) (E := M) (K := R) 1 0
  have hz : z * z = z := by
    apply splitProj_injective (F := k) (E := M)
    · rw [_root_.map_mul, hz₁, one_mul]
    · rw [_root_.map_mul, hz₂, mul_zero]
  have hcz : centerConj k M R z = 1 - z := by
    apply splitProj_injective (F := k) (E := M)
    · rw [splitProj₁_centerConj, _root_.map_sub, _root_.map_one, hz₁, hz₂, sub_self]
    · rw [splitProj₂_centerConj, _root_.map_sub, _root_.map_one, hz₁, hz₂, sub_zero]
  let S := L ⊗[k] R
  let a : R →ₐ[k] S := Algebra.TensorProduct.includeRight
  let t : R ⊗[k] M →ₐ[k] S ⊗[k] M := Algebra.TensorProduct.map a (AlgHom.id k M)
  let e := centerMap k M B S (t z)
  have ht (w : R ⊗[k] M) : centerConj k M S (t w) = t (centerConj k M R w) := by
    induction w using TensorProduct.inductionOn with
    | tmul r m => rfl
    | add x y hx hy =>
      rw [map_add t, map_add (centerConj k M S), hx, hy, map_add (centerConj k M R), map_add t]
  have hs (m : M) : asFirstKind s (algebraMap M B m) = algebraMap M B (conjugation k M m) := by
    rw [← conjugation_unique k M _ (cmConjugation_ne_one k M)]
    exact D.involution.onCenter m
  refine ⟨e, ?_, centerMap_commute k M B S (t z), ?_⟩
  · change centerMap k M B S (t z) * centerMap k M B S (t z) = centerMap k M B S (t z)
    rw [← _root_.map_mul, ← _root_.map_mul, hz]
  · change (asFirstKind s).baseChange S (centerMap k M B S (t z)) = _
    rw [baseChange_centerMap S _ hs, ht, hcz, _root_.map_sub, _root_.map_one,
      _root_.map_sub, _root_.map_one]

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rationalUpperPoint_coefficient (R : Type) [CommRing R] [Algebra k R]
    (y : RationalGroupPoints k H) :
    let b : k →ₐ[k] R := Algebra.ofId k R
    let a : L →ₐ[k] L ⊗[k] R := Algebra.TensorProduct.includeLeft
    AffineWeil.unitGroundPointsEquiv k L G (T[R])
        ((H).affinePointMap (CommAlgCat.ofHom b) y) =
      (G).affinePointMap (CommAlgCat.ofHom a) (rationalUpperPoint D y) := by
  let b : k →ₐ[k] R := Algebra.ofId k R
  let a : L →ₐ[k] L ⊗[k] R := Algebra.TensorProduct.includeLeft
  let t := Algebra.TensorProduct.lTensor (S := L) L b
  let q := AffineWeil.unitGroundPointsEquiv k L G (T[k]) y
  let f := rationalTensorCoefficients (k := k) (L := L)
  have ht : t.restrictScalars k = a.comp f := by
    apply Algebra.TensorProduct.ext'
    intro r j
    change (r ⊗ₜ[k] algebraMap k R j) =
      ((j • r) ⊗ₜ[k] (1 : R))
    rw [Algebra.algebraMap_eq_smul_one j, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  have hbase := affinePointsBaseChangeMulEquiv_naturality k L (L ⊗[k] k) (L ⊗[k] R) G t q
  have hleft := AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) b y
  change (affinePointsBaseChangeMulEquiv k L (L ⊗[k] R) G).symm
      (AffineWeil.pointsEquiv k L (AffineWeil.unitBaseChange k L G) R
        ((H).affinePointMap (CommAlgCat.ofHom b) y)) =
    (G).affinePointMap (CommAlgCat.ofHom a)
      ((G).affinePointMap (CommAlgCat.ofHom f) q)
  rw [hleft]
  have hq :
      affinePointsBaseChangeMulEquiv k L (L ⊗[k] k) G q =
        AffineWeil.pointsEquiv k L (AffineWeil.unitBaseChange k L G) k y :=
    (affinePointsBaseChangeMulEquiv k L (L ⊗[k] k) G).apply_symm_apply _
  rw [← hq]
  change (affinePointsBaseChangeMulEquiv k L (L ⊗[k] R) G).symm
      ((AffineWeil.unitBaseChange k L G).affinePointMap (CommAlgCat.ofHom t)
        ((affinePointsBaseChangeMulEquiv k L (L ⊗[k] k) G) q)) = _
  rw [hbase, MulEquiv.symm_apply_apply, ht]
  change _ = ((G).affinePointMap (CommAlgCat.ofHom a) |>.comp
    ((G).affinePointMap (CommAlgCat.ofHom f))) q
  rw [← GroupScheme.affinePointMap_comp]
  rfl

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rationalOrderedNorm_geometric (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) :
    ∃ g : RationalGroupPoints k G, ∀ (R : Type) [Field R] [Algebra k R] [IsAlgClosed R],
      let a := CommAlgCat.ofHom (Algebra.ofId k R)
      IsTwistedConjugate ⊤ (MonoidHom.id _)
        ((H).affinePointMap a Nₕ[y])
        ((G).affinePointsTarget (AffineWeil.unit k L G) (T[R]) ((G).affinePointMap a g)) := by
  let : Algebra M (P[y]) := rationalFixedCMAlgebra D y
  let : IsScalarTower k M (P[y]) := rationalFixedCMTower D y
  obtain ⟨f, hf⟩ := rationalFixed_globalEmbedding D y hy
  obtain ⟨u, hu⟩ := rationalFixed_embeddingConjugate D y hy f
  obtain ⟨x, c, hx, hxN, hxc, hcm⟩ := rationalFixed_orderedNormData D y
  let f₀ := f.restrictScalars k
  let v : Bˣ := Units.map f₀.toMonoidHom hx.unit
  have hv : (v : B) = f x := congrArg f₀ hx.unit_spec
  let p : (s).similitudes := ⟨(v, c), ((s).mem_similitudes_iff _).2 (by
    change (v : B) * s v = algebraMap k B (c : k)
    rw [hv, ← hf x]
    calc
      f₀ x * f₀ (rationalFixedInvolution D y x) =
          f₀ (x * rationalFixedInvolution D y x) := (_root_.map_mul f₀ _ _).symm
      _ = algebraMap k B (c : k) := (congrArg f₀ hxc).trans (f₀.commutes c))⟩
  let g := (SchemeModel.affinePointsEquiv D.basis s (T[k])).symm ((s).basePointsEquiv p)
  refine ⟨g, ?_⟩
  intro R _ _ _
  let S := L ⊗[k] R
  let b : k →ₐ[k] R := Algebra.ofId k R
  let i : L →ₐ[k] S := Algebra.TensorProduct.includeLeft
  let j := AffineWeil.unit k L G
  let e := (AffineWeil.unitGroundPointsEquiv k L G (T[R])).trans
    (SchemeModel.affinePointsEquiv D.basis s (T[S]))
  let N := (H).affinePointMap (CommAlgCat.ofHom b) Nₕ[y]
  let J := (G).affinePointsTarget j (T[R]) ((G).affinePointMap (CommAlgCat.ofHom b) g)
  let C := (s).baseChange S
  let w : A →ₐ[k] S ⊗[k] B := changeCoefficients i
  let m := Units.map (algebraMap k S : k →+* S).toMonoidHom c
  let N₀ := rationalUpperCoordinates D Nₕ[y]
  let X := C.underlyingUnit (e N)
  let Y := C.underlyingUnit (e J)
  have hN : e N = (s).baseChangeMap (CommAlgCat.ofHom i) N₀ := by
    change SchemeModel.affinePointsEquiv D.basis s (T[S])
      (AffineWeil.unitGroundPointsEquiv k L G (T[R]) N) = _
    rw [rationalUpperPoint_coefficient D R Nₕ[y], GroupScheme.affinePointMap_apply]
    exact SchemeModel.affinePointsEquiv_naturality D.basis s _ _
  have hJ : e J = (s).baseChangeMap (CommAlgCat.ofHom (Algebra.ofId k S)) ((s).basePointsEquiv p) := by
    change SchemeModel.affinePointsEquiv D.basis s (T[S])
      (AffineWeil.unitGroundPointsEquiv k L G (T[R]) J) = _
    rw [show J = (G).affinePointsTarget j (T[R])
        ((G).affinePointMap (CommAlgCat.ofHom b) g) from rfl, AffineWeil.unitGroundPointsEquiv_unit]
    have hcomp : (Algebra.TensorProduct.includeRight : R →ₐ[k] S).comp b =
        Algebra.ofId k S := Subsingleton.elim _ _
    change SchemeModel.affinePointsEquiv D.basis s (T[S])
      ((G).affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[k] S))
        ((G).affinePointMap (CommAlgCat.ofHom b) g)) = _
    rw [← MonoidHom.comp_apply, ← GroupScheme.affinePointMap_comp]
    change SchemeModel.affinePointsEquiv D.basis s (T[S])
      ((G).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.includeRight : R →ₐ[k] S).comp b)) g) = _
    rw [hcomp, GroupScheme.affinePointMap_apply, SchemeModel.affinePointsEquiv_naturality]
    exact congrArg ((s).baseChangeMap (CommAlgCat.ofHom (Algebra.ofId k S)))
      ((SchemeModel.affinePointsEquiv D.basis s (T[k])).apply_symm_apply ((s).basePointsEquiv p))
  have hX : (X : S ⊗[k] B) = w x.val := by
    change (C.underlyingUnit (e N) : S ⊗[k] B) = _
    rw [hN, hxN]
    rfl
  have hY : (Y : S ⊗[k] B) = w ((1 : L) ⊗ₜ[k] f x) := by
    change (C.underlyingUnit (e J) : S ⊗[k] B) = _
    rw [hJ]
    change ((Algebra.ofId k S) 1) ⊗ₜ[k] (v : B) = (i 1) ⊗ₜ[k] f x
    rw [_root_.map_one, _root_.map_one, hv]
  have hNm : C.multiplier (e N) = m := by
    rw [hN]
    apply Units.ext
    change i ((s).baseChange L |>.multiplier N₀ : L) = algebraMap k S (c : k)
    rw [← hcm]
    exact i.commutes c
  have hJm : C.multiplier (e J) = m := by rw [hJ]; rfl
  have hXm : (X, m) ∈ C.similitudes := by
    rw [← hNm]
    exact (e N).property
  have hYm : (Y, m) ∈ C.similitudes := by
    rw [← hJm]
    exact (e J).property
  let U := Units.map w.toMonoidHom u
  have hXY : X = U * Y * U⁻¹ := by
    apply Units.ext
    rw [hX, Units.val_mul, Units.val_mul, hY]
    exact (congrArg w (hu x)).trans (by rw [_root_.map_mul, _root_.map_mul]; rfl)
  obtain ⟨z, hz, hzC, hzσ⟩ := exists_geometricCentralIdempotent D R
  obtain ⟨d, hd⟩ := unitary_conjugator_of_central_idempotent C z hz hzC hzσ
    X Y U m hXm hYm hXY
  change IsTwistedConjugate ⊤ (MonoidHom.id _) N J
  refine ⟨e.symm (C.unitaryInclusion d), Subgroup.mem_top _, ?_⟩
  apply e.injective
  rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, MonoidHom.id_apply,
    MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · change d.val⁻¹ * X * d.val = Y
    rw [hd]
    simp [mul_assoc]
  · change (1 : Sˣ)⁻¹ * C.multiplier (e N) * 1 = C.multiplier (e J)
    rw [hNm, hJm, inv_one, one_mul, mul_one]

set_option maxRecDepth 2000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem rationalOrderedNorm_localStableClass (y : RationalGroupPoints k H)
    (hy : IsSimilitudeTwistedTraceRepresentative D (rationalNormOne k H y)) :
    ∃ (g : RationalGroupPoints k G) (z : PlaceGroupPoints k G (.inr D.v₁)),
      IsSimilitudeRegularAt (SchemeModel.scalarTorus D.basis s) D.v₁ true z ∧
      SimilitudeStablyConjugate z (atPlace k G (.inr D.v₁) (rational k G g)) ∧
      IsSimilitudeStableNorm (k := k) (F := k) (AffineWeil.unit k L G) Frob l g y := by
  let j := AffineWeil.unit k L G
  obtain ⟨g, hg⟩ := rationalOrderedNorm_geometric D y hy
  obtain ⟨z, hz, hy⟩ := hy
  let F := FiniteCompletion k D.v₁
  let R := AlgebraicClosure F
  let a := CommAlgCat.ofHom (Algebra.ofId k F)
  let b := CommAlgCat.ofHom (IsScalarTower.toAlgHom k F R)
  let c := CommAlgCat.ofHom (Algebra.ofId k R)
  have hab : a ≫ b = c := by
    change CommAlgCat.ofHom ((IsScalarTower.toAlgHom k F R).comp (Algebra.ofId k F)) = _
    congr 1
  have hloc (J : GroupScheme (Spec (CommRingCat.of k))) [IsAffine J.X.left]
      (p : RationalGroupPoints k J) :
      atPlace k J (.inr D.v₁) (rational k J p) = J.affinePointMap a p := by
    change ((J.affinePointMap (CommAlgCat.ofHom (adeleProjection k (.inr D.v₁)))).comp
      (J.affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (Adeles k))))) p = _
    rw [← affinePointMap_comp]
    congr 2
  let θF := (H).affinePointsTarget (Frob).asIso.hom (T[F])
  have hn : (H).affinePointMap a Nₕ[y] =
      similitudeOrderedNorm θF l ((H).affinePointMap a y) := by
    have hθ : Function.Semiconj ((H).affinePointMap a)
        ((H).affinePointsTarget (Frob).asIso.hom (T[k])) θF :=
      fun u => DFunLike.congr_fun ((H).affinePointsTarget_naturality (Frob).asIso.hom a) u
    rw [similitudeOrderedNorm, similitudeOrderedNorm, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun m _ => (hθ.iterate_right m) y)
  change IsSimilitudeStableNorm j Frob l z
    (atPlace k H (.inr D.v₁) (rational k H y)) at hy
  rw [hloc H] at hy
  change IsTwistedConjugate ⊤ (MonoidHom.id _)
    ((H).affinePointMap b (similitudeOrderedNorm θF l ((H).affinePointMap a y)))
    ((H).affinePointMap b ((G).affinePointsTarget j (T[F]) z)) at hy
  have hj : (H).affinePointMap b ((G).affinePointsTarget j (T[F]) z) =
      (G).affinePointsTarget j (T[R]) ((G).affinePointMap b z) :=
    DFunLike.congr_fun ((G).affinePointsTarget_naturality j b) z
  rw [← hn, ← MonoidHom.comp_apply, ← affinePointMap_comp, hab, hj] at hy
  have h := hy.symm.trans (hg R)
  let p : L →ₐ[k] R := IsAlgClosed.lift
  let q : L ⊗[k] R →ₐ[k] R :=
    Algebra.TensorProduct.lift p (AlgHom.id k R) fun _ _ => Commute.all _ _
  let e := (AffineWeil.unitGroundPointsEquiv k L G (T[R])).toMonoidHom
  let t := ((G).affinePointMap (CommAlgCat.ofHom q)).comp e
  have ht (w : (G).affinePoints (T[R])) :
      t ((G).affinePointsTarget j (T[R]) w) = w := by
    change (G).affinePointMap (CommAlgCat.ofHom q)
      (AffineWeil.unitGroundPointsEquiv k L G (T[R]) ((G).affinePointsTarget j (T[R]) w)) = _
    rw [AffineWeil.unitGroundPointsEquiv_unit]
    change (((G).affinePointMap (CommAlgCat.ofHom q)).comp
      ((G).affinePointMap (CommAlgCat.ofHom
        (Algebra.TensorProduct.includeRight : R →ₐ[k] L ⊗[k] R)))) w = _
    rw [← affinePointMap_comp]
    have heq : CommAlgCat.ofHom (Algebra.TensorProduct.includeRight : R →ₐ[k] L ⊗[k] R) ≫
        CommAlgCat.ofHom q = 𝟙 (T[R]) :=
      CommAlgCat.hom_ext (Algebra.TensorProduct.lift_comp_includeRight p (AlgHom.id k R)
        (fun _ _ => Commute.all _ _))
    rw [heq, affinePointMap_id, MonoidHom.id_apply]
  refine ⟨g, z, hz, ?_, ?_⟩
  · rw [hloc G]
    change IsTwistedConjugate ⊤ (MonoidHom.id _)
      ((G).affinePointMap b z) ((G).affinePointMap b ((G).affinePointMap a g))
    rw [← MonoidHom.comp_apply (g := (G).affinePointMap b), ← affinePointMap_comp, hab]
    obtain ⟨w, _, hw⟩ := h
    have hw' := congrArg t hw
    rw [_root_.map_mul, _root_.map_mul, _root_.map_inv, MonoidHom.id_apply, ht, ht] at hw'
    exact ⟨t w, Subgroup.mem_top _, hw'⟩
  · change IsTwistedConjugate ⊤ (MonoidHom.id _)
      ((H).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k))) Nₕ[y])
      ((H).affinePointMap (CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k)))
        ((G).affinePointsTarget j (T[k]) g))
    let b₀ := CommAlgCat.ofHom (Algebra.ofId k (AlgebraicClosure k))
    have hj₀ : (H).affinePointMap b₀ ((G).affinePointsTarget j (T[k]) g) =
        (G).affinePointsTarget j (T[AlgebraicClosure k]) ((G).affinePointMap b₀ g) :=
      DFunLike.congr_fun ((G).affinePointsTarget_naturality j b₀) g
    rw [hj₀]
    exact hg (AlgebraicClosure k)

private theorem rationalOrdinary_stableConjugacy
    (g g' : RationalGroupPoints k G)
    (h : IsSimilitudeAdelicStableClass g
      (Langlands.Global.AdelicGroupPoints.rationalNormOne k G g').val) :
    SimilitudeStablyConjugate g g' :=
  (isSimilitudeAdelicStableClass_rational_iff D.v₁ g g').mp h

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- A twisted rational representative with regular elliptic local norm has an
ordinary rational stable norm representative on the same inner form. -/
theorem similitudeRationalNormDescent : SimilitudeRationalNormDescent D := by
  constructor
  · intro y hy
    obtain ⟨g, z, hz, hzg, hN⟩ := rationalOrderedNorm_localStableClass D y hy
    refine ⟨g, ?_, hN,
      (isSimilitudeAdelicNormClass_rational_iff D.v₁ (AffineWeil.unit k L G)
        Frob l g y).mpr hN⟩
    let F := FiniteCompletion k D.v₁
    let R := AlgebraicClosure F
    let b := Spec.algebraMap k F
    let Gv := (GroupScheme.baseChange b).obj G
    let x := atPlace k G (.inr D.v₁) (rational k G g)
    let e := affinePointsBaseChangeMulEquiv k F F G
    let eR := affinePointsBaseChangeMulEquiv k F R G
    let a := Algebra.ofId F R
    have hn (p : PlaceGroupPoints k G (.inr D.v₁)) :
        Gv.affinePointMap (CommAlgCat.ofHom a) (e p) =
          eR (geometricPointMap (F := F) G p) :=
      affinePointsBaseChangeMulEquiv_naturality k F F R G a p
    have hzx : SimilitudeStablyConjugate (e z) (e x) := by
      obtain ⟨c, _, hc⟩ := hzg
      refine ⟨eR c, Subgroup.mem_top _, ?_⟩
      change (eR c)⁻¹ * Gv.affinePointMap (CommAlgCat.ofHom a) (e z) * (eR c) =
        Gv.affinePointMap (CommAlgCat.ofHom a) (e x)
      rw [hn, hn]
      simpa only [_root_.map_mul, _root_.map_inv, MonoidHom.id_apply] using congrArg eR hc
    obtain ⟨i, hi⟩ := hz
    have hcentral := ((SchemeModel.scalarTorus_isCentral D.basis s).baseChange b).comp i.hom
    change IsSimilitudeRegularAt (SchemeModel.scalarTorus D.basis s) D.v₁ true x
    exact ⟨i, similitudeStableRegularity F Gv _ true (e z) (e x) hcentral hi hzx⟩
  · intro g g' _ h
    exact rationalOrdinary_stableConjugacy D g g' h

end Descent

end Langlands.BaseChange.Unitary
