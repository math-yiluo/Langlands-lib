import Langlands.Covering.KazhdanPatterson.KPArchimedeanPartialIntegralConvergence
import Langlands.Covering.KazhdanPatterson.KPCoveredLocalIntertwiningComposition

/-! # Splitting one place from a partial archimedean inversion integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

local notation "r" => (m + 1)
local notation "W" => Equiv.Perm (Fin r)
local notation "I" => ArchimedeanPlaceIndex K
local notation "F" => archimedeanPlaceScalar K
local notation "P" q:max => (kpArchimedeanPlaceModel q)
local notation "X" w:max q:max => (InversionRoot (w q) → F q)
local notation "XA(" s ", " w ")" => KPPartialArchimedeanInversionCoordinates s w
local notation "M" w:max q:max => (Measure.pi fun _ : InversionRoot (w q) => kpArchimedeanScalarMeasure q)
local notation "MA(" s ", " w ")" => kpPartialArchimedeanInversionMeasure s w

private def archimedeanEraseEquiv (s : Finset I) (q : s) : {v : s // v ≠ q} ≃ ↥(s.erase q.val) where
  toFun v := ⟨v.val.val, Finset.mem_erase.mpr ⟨fun h => v.property (Subtype.ext h), v.val.property⟩⟩
  invFun v := ⟨⟨v.val, Finset.mem_of_mem_erase v.property⟩,
    fun h => (Finset.ne_of_mem_erase v.property) (congrArg Subtype.val h)⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

private local instance archimedeanOnePlaceUnique (s : Finset I) (q : s) :
    Unique {v : s // v = q} where
  default := ⟨q, rfl⟩
  uniq v := Subtype.ext v.property

/-- Split the dependent inversion coordinates into those at one place and
those at the remaining places. -/
def kpPartialArchimedeanSplit (s : Finset I) (w : I → W) (q : s) :
    XA(s, w) ≃ᵐ X w q.val × XA(s.erase q.val, w) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun v : s => X w v.val) (fun v => v = q)).trans
    ((MeasurableEquiv.piUnique (fun v : {v : s // v = q} => X w v.val.val)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun v : s.erase q.val => X w v.val) (archimedeanEraseEquiv s q)))

omit [NumberField K] in
@[simp]
theorem kpPartialArchimedeanSplit_fst (s : Finset I) (w : I → W) (q : s) (x : XA(s, w)) :
    (kpPartialArchimedeanSplit s w q x).1 = x q := rfl

omit [NumberField K] in
@[simp]
theorem kpPartialArchimedeanSplit_snd (s : Finset I) (w : I → W) (q : s) (x : XA(s, w))
    (v : s.erase q.val) :
    (kpPartialArchimedeanSplit s w q x).2 v = x ⟨v.val, Finset.mem_of_mem_erase v.property⟩ := by
  let e := archimedeanEraseEquiv s q
  let v' := e.symm v
  have hv : e v' = v := e.apply_symm_apply v
  change MeasurableEquiv.piCongrLeft (fun v : s.erase q.val => X w v.val) e
    (fun j : {j : s // j ≠ q} => x j.val) v = _
  rw [← hv, MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

omit [NumberField K] in
theorem measurePreserving_kpPartialArchimedeanSplit (s : Finset I) (w : I → W) (q : s) :
    MeasurePreserving (kpPartialArchimedeanSplit s w q) MA(s, w)
      ((M w q.val).prod MA(s.erase q.val, w)) := by
  let (v : I) : SigmaFinite (M w v) := Measure.pi.sigmaFinite _
  let μ₁ (v : {v : s // v = q}) := M w v.val.val
  have hπ : (@Measure.pi {v : s // v = q} _ (Fintype.subtypeEq q) _ μ₁) =
      @Measure.pi {v : s // v = q} _ (Subtype.fintype fun v => v = q) _ μ₁ :=
    congrArg (fun inst : Fintype {v : s // v = q} => @Measure.pi _ _ inst _ μ₁)
      (Subsingleton.elim _ _)
  have hs := measurePreserving_piEquivPiSubtypeProd (fun v : s => M w v.val) (fun v => v = q)
  rw [← hπ] at hs
  exact (MeasurePreserving.prod
    (measurePreserving_piUnique μ₁)
    (measurePreserving_piCongrLeft (fun v : s.erase q.val => M w v.val) (archimedeanEraseEquiv s q))).comp
      hs

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option quotPrecheck false

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" q:max => (P q).coveredFactor p

set_option quotPrecheck true

/-- The place argument of the coordinate split multiplies the remaining argument on the left. -/
theorem kpPartialArchimedeanInversionArgument_split (s : Finset I) (w : I → W) (q : s)
    (b : ∀ j : I, V j) (x : XA(s, w)) :
    kpPartialArchimedeanInversionArgument D hA s w b x =
      (kpArchimedeanLocalInversionArgument D hA q.val (w q.val) (b q.val) (x q) : E) *
        kpPartialArchimedeanInversionArgument D hA (s.erase q.val) w b
          (kpPartialArchimedeanSplit s w q x).2 := by
  let u (j : I) : V j :=
    if hj : j ∈ s then kpArchimedeanLocalInversionArgument D hA j (w j) (b j) (x ⟨j, hj⟩) else 1
  change kpArchimedeanCoverProduct D s u = _
  have hu : kpArchimedeanCoverProduct D s u =
      (u q.val : E) * kpArchimedeanCoverProduct D (s.erase q.val) u := by
    conv_lhs =>
      rw [← Finset.insert_erase q.property,
        kpArchimedeanCoverProduct_insert D _ _ (Finset.notMem_erase _ _)]
  rw [hu]
  congr 1
  · simp only [u, dite_eq_left q.property]
  · simp only [kpPartialArchimedeanInversionArgument, kpArchimedeanCoverProduct]
    apply Finset.noncommProd_congr rfl
    intro j hj
    simp only [u, dite_eq_left (Finset.mem_of_mem_erase hj), dite_eq_left hj,
      kpPartialArchimedeanSplit_snd]

/-- For an absolutely integrable partial kernel, one place can be integrated first. -/
def KPPartialArchimedeanInversionIntegralSplitStatement : Prop :=
  ∀ (s : Finset I) (w : I → W) (q : s) (b : ∀ j : I, V j) (f : E → ℂ) (g : E),
    let a := kpPartialArchimedeanInversionArgument D hA s w b
    let aRest := kpPartialArchimedeanInversionArgument D hA (s.erase q.val) w b
    let aOne := kpArchimedeanLocalInversionArgument D hA q.val (w q.val) (b q.val)
    Integrable (fun x => f (a x * g)) MA(s, w) →
    Integrable (fun x : X w q.val × XA(s.erase q.val, w) => f ((aOne x.1 : E) * (aRest x.2 * g)))
      ((M w q.val).prod MA(s.erase q.val, w)) ∧
    kpPartialArchimedeanInversionIntegral D hA s w b f g =
      ∫ y, kpCoveredLocalIntertwiningIntegral (kpArchimedeanScalarMeasure q.val)
        (kpArchimedeanUpperSplitting D hA q.val) (V q.val).subtype (w q.val) (b q.val)
        f (aRest y * g) ∂MA(s.erase q.val, w)

theorem kpPartialArchimedeanInversionIntegralSplit :
    KPPartialArchimedeanInversionIntegralSplitStatement D hA := by
  intro s w q b f g a aRest aOne hint
  let e := kpPartialArchimedeanSplit s w q
  have hmp := (measurePreserving_kpPartialArchimedeanSplit s w q).symm e
  let F₀ (x : XA(s, w)) := f (a x * g)
  let F₁ (x : X w q.val × XA(s.erase q.val, w)) := f ((aOne x.1 : E) * (aRest x.2 * g))
  have he (x : X w q.val × XA(s.erase q.val, w)) : F₀ (e.symm x) = F₁ x := by
    dsimp only [F₀, a, F₁, aOne, aRest]
    rw [kpPartialArchimedeanInversionArgument_split D hA s w q b,
      ← kpPartialArchimedeanSplit_fst s w q (e.symm x), show kpPartialArchimedeanSplit s w q (e.symm x) = x
        from e.apply_symm_apply x, mul_assoc]
  have hint' : Integrable F₁ ((M w q.val).prod MA(s.erase q.val, w)) :=
    ((hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint).congr (ae_of_all _ he)
  refine ⟨hint', ?_⟩
  change (∫ x, F₀ x ∂MA(s, w)) = _
  rw [← hmp.integral_comp' F₀]
  calc
    _ = ∫ x, F₁ x ∂((M w q.val).prod MA(s.erase q.val, w)) := integral_congr_ae (ae_of_all _ he)
    _ = _ := integral_prod_symm _ hint'

/-- When all selected Weyl elements are the identity, the inversion
integral evaluates at the product of the supplied lifts. -/
theorem kpPartialArchimedeanInversionIntegral_of_one (s : Finset I) (w : I → W)
    (b : ∀ q : I, V q) (hw : ∀ q ∈ s, w q = 1) (f : E → ℂ) (g : E) :
    kpPartialArchimedeanInversionIntegral D hA s w b f g =
      f (kpArchimedeanCoverProduct D s b * g) := by
  let hEmpty (q : s) : IsEmpty (InversionRoot (w q.val)) := by
    rw [hw q.val q.property]
    refine ⟨fun i => ?_⟩
    have h := i.property.2
    simp only [inv_one, Equiv.Perm.coe_one, id_eq] at h
    exact lt_asymm i.property.1 h
  have harg (x : XA(s, w)) :
      kpPartialArchimedeanInversionArgument D hA s w b x = kpArchimedeanCoverProduct D s b := by
    simp only [kpPartialArchimedeanInversionArgument, kpArchimedeanCoverProduct]
    apply Finset.noncommProd_congr rfl
    intro q hq
    simp only [dite_eq_left hq]
    let : IsEmpty (InversionRoot (w q)) := hEmpty ⟨q, hq⟩
    let e := inversionCoordinates («F» := F q) (w q)
    let a := e.symm (x ⟨q, hq⟩)
    have he : a = 1 := e.injective (Subsingleton.elim _ _)
    let u : GeneralLinear.upperUnipotent (m + 1) (F q) :=
      ⟨a.val, inversionUnipotent_le_upperUnipotent (w q) a.property⟩
    have hu : u = 1 := by
      apply Subtype.ext
      change a.val = ((1 : inversionUnipotent (F q) (w q))).val
      exact congrArg Subtype.val he
    change (↑(b q * kpArchimedeanUpperSplitting D hA q u) : E) = ↑(b q)
    rw [hu, map_one, mul_one]
  have hmass : MA(s, w) Set.univ = 1 := by
    let (q : I) : SigmaFinite (M w q) := Measure.pi.sigmaFinite _
    rw [kpPartialArchimedeanInversionMeasure, Measure.pi_univ]
    refine Finset.prod_eq_one fun q _ => ?_
    let : IsEmpty (InversionRoot (w q.val)) := hEmpty q
    rw [Measure.pi_of_empty]
    exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  simp only [kpPartialArchimedeanInversionIntegral, harg, integral_const, measureReal_def,
    hmass, ENNReal.toReal_one, one_smul]

end Langlands.KazhdanPatterson
