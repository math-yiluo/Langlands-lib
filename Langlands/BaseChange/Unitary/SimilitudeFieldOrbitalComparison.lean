import Langlands.BaseChange.Unitary.SimilitudeFieldDescent
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitalIntegral
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.BaseChange.RegularCommutantBaseChange
import Langlands.BaseChange.RegularOrbitalProfiles

/-! # Unit orbital integrals on corresponding regular similitude classes in the field case -/

noncomputable section

set_option autoImplicit false

open Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Topology
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- Two conjugations that agree on an element agree on everything commuting with it, when the
centralizer of that element is commutative. -/
theorem conj_agree_of_commute_centralizer {A : Type*} [Group A] {a z p q : A}
    (hpq : p * a * p⁻¹ = q * a * q⁻¹) (hz : Commute z a)
    (hc : ∀ {s t : A}, Commute s a → Commute t a → Commute s t) :
    p * z * p⁻¹ = q * z * q⁻¹ := by
  have h : Commute (q⁻¹ * p) a := by
    show (q⁻¹ * p) * a = a * (q⁻¹ * p)
    calc
      _ = q⁻¹ * (p * a * p⁻¹) * p := by group
      _ = _ := by rw [hpq]; group
  calc
    _ = q * ((q⁻¹ * p) * z) * p⁻¹ := by group
    _ = _ := by rw [(hc h hz).eq]; group

namespace KottwitzLevel

variable {A : Type*} [Group A] (L : KottwitzLevel A) (t : KottwitzTwist L.l)

/-- The twisting automorphism of a Kottwitz level, as an endomorphism of the extended group.
Its instance arguments are those of a general Kottwitz level, so that it agrees syntactically
with the twisting in `KottwitzLevel.centralizer` after specialization. -/
abbrev thetaHom : L.GE →* L.GE := (L.theta t).toMonoidHom

theorem thetaHom_apply (y : L.GE) : L.thetaHom t y = L.theta t y := rfl

end KottwitzLevel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (D : UnramifiedSimilitudeDatum F n)

theorem upper_multiplier_baseChange (g : D.base.G) :
    D.upper.multiplier (D.baseChange g) =
      Units.map (algebraMap F D.extension.L).toMonoidHom (D.base.multiplier g) := rfl

namespace FieldCompletedCoordinates

variable {D} (P : D.FieldCompletedCoordinates)

/-- Completed coordinates of extended linear units, with trivial multiplier entries. -/
def linearMap : D.upper.H →* (Fin (P.k + 1) → CompletedSimilitudeAmbient F n) :=
  MonoidHom.pi fun r => (Units.map (P.matrixCoord r).toMonoidHom).prod 1

/-- Conjugating the matrix of an extended similitude by a linear unit, without changing the
multiplier, conjugates its completed coordinates by the coordinates of that unit. -/
theorem groupMap_eq_of_conj {g g' : D.upper.G} {h : D.upper.H}
    (hm : D.upper.matrixUnit g' = MulAut.conj h (D.upper.matrixUnit g))
    (hν : D.upper.multiplier g' = D.upper.multiplier g) :
    P.groupMap g' = P.linearMap h * P.groupMap g * (P.linearMap h)⁻¹ := by
  funext r
  refine Prod.ext ?_ ?_
  · show Units.map (P.matrixCoord r).toMonoidHom (D.upper.matrixUnit g') =
      Units.map (P.matrixCoord r).toMonoidHom h *
        Units.map (P.matrixCoord r).toMonoidHom (D.upper.matrixUnit g) *
          (Units.map (P.matrixCoord r).toMonoidHom h)⁻¹
    rw [hm, MulAut.conj_apply, map_mul, map_mul, map_inv]
  · show Units.map ((P.coord r).comp D.upper.scalar).toMonoidHom (D.upper.multiplier g') =
      1 * Units.map ((P.coord r).comp D.upper.scalar).toMonoidHom (D.upper.multiplier g) * 1⁻¹
    rw [hν, one_mul, inv_one, mul_one]

/-- Every completed coordinate factors through one factor of the extended coefficients. -/
theorem exists_coord_factor [IsDomain (Integers F)] (r : Fin (P.k + 1)) :
    ∃ (w : D.upper.unitary.W) (f : D.upper.unitary.B w →+* FractionRing (Integers F)),
      ∀ y : D.upper.M, P.coord r y = f (y w) := by
  classical
  let := Fintype.ofFinite D.upper.unitary.W
  have hsum : ∑ w : D.upper.unitary.W, P.coord r (Pi.single w 1) ≠ 0 := by
    rw [← _root_.map_sum, show (∑ w : D.upper.unitary.W,
      (Pi.single w 1 : D.upper.unitary.Coefficients)) = 1 from Finset.univ_sum_single 1, map_one]
    exact one_ne_zero
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  obtain ⟨f, hf⟩ := D.upper.unitary.exists_factor_of_single_ne_zero (P.coord r) w hw
  exact ⟨w, f, hf⟩

/-- The centralizer of the completed coordinates of a regular semisimple extended similitude
is commutative. -/
theorem commute_of_commute_groupMap [IsDomain (Integers F)] {g : D.upper.G}
    (hg : D.upper.IsRegularSemisimple g)
    {s t : Fin (P.k + 1) → CompletedSimilitudeAmbient F n}
    (hs : Commute s (P.groupMap g)) (ht : Commute t (P.groupMap g)) : Commute s t := by
  show s * t = t * s
  funext r
  obtain ⟨w, f, hf⟩ := P.exists_coord_factor r
  let X : Matrix (Fin n) (Fin n) (FractionRing (Integers F)) :=
    ((P.groupMap g r).1 : Matrix (Fin n) (Fin n) (FractionRing (Integers F)))
  have hX : X = ((D.upper.matrixUnit g : D.upper.unitary.R) w).map f := by
    ext i l
    exact hf _
  have hsep : X.charpoly.Separable := by
    rw [hX, Matrix.charpoly_map]
    exact (hg w).map
  have hcomp (u : Fin (P.k + 1) → CompletedSimilitudeAmbient F n)
      (hu : Commute u (P.groupMap g)) :
      Commute ((u r).1 : Matrix (Fin n) (Fin n) (FractionRing (Integers F))) X :=
    congrArg (fun p : Fin (P.k + 1) → CompletedSimilitudeAmbient F n =>
      ((p r).1 : Matrix (Fin n) (Fin n) (FractionRing (Integers F)))) hu.eq
  obtain ⟨b, hb⟩ := exists_eq_sum_pow_of_commute X hsep _ (hcomp s hs)
  have htX := hcomp t ht
  refine Prod.ext (Units.ext ?_) (mul_comm _ _)
  change ((s r).1 : Matrix (Fin n) (Fin n) (FractionRing (Integers F))) * (t r).1 =
    ((t r).1 : Matrix (Fin n) (Fin n) (FractionRing (Integers F))) * (s r).1
  rw [hb]
  exact (Commute.sum_left _ _ _ fun (i : Fin n) _ => (htX.symm.pow_left (i : ℕ)).smul_left (b i)).eq

section Topology

variable [IsDomain (Integers F)] [IsDiscreteValuationRing (Integers F)]

private local instance : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
private local instance : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
private local instance : IsValuativeTopology (FractionRing (Integers F)) :=
  frobeniusCompletion_isValuativeTopology F

variable [NeZero n]

local notation "A" => Fin (P.k + 1) → CompletedSimilitudeAmbient F n
local notation "θG" => MonoidHom.id D.base.G
local notation "θH" => D.action.toMonoidHom
local notation "θE" => KottwitzLevel.thetaHom P.level P.twist

set_option maxHeartbeats 2000000 in
/-- `upperEquiv_action`, stated with the twisting maps as monoid endomorphisms. -/
theorem upperEquiv_actionHom (x : D.upper.G) : P.upperEquiv (θH x) = θE (P.upperEquiv x) := by
  apply Subtype.ext
  rw [MulEquiv.coe_toMonoidHom, KottwitzLevel.thetaHom_apply, KottwitzLevel.theta_apply,
    P.upperEquiv_val, P.upperEquiv_val, P.groupMap_action]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The transport of the centralizer of `γ` to the centralizer of `x` and then through
Kottwitz's witness agrees with its transport to the twisted centralizer of `δ`. -/
theorem centralizer_transport {γ x : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) {hG : D.base.H} {hH : D.upper.H}
    (hx : MulAut.conj hG (D.base.matrixUnit γ) = D.base.matrixUnit x)
    (hνx : D.base.multiplier γ = D.base.multiplier x)
    (hδ : MulAut.conj hH (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hνδ : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ))
    {c : A} (hc : P.level.correspondsThrough P.twist (P.baseEquiv x) (P.upperEquiv δ) c)
    (e : P.level.ordinaryCentralizer (P.baseEquiv x) ≃ₜ*
      P.level.centralizer P.twist (P.upperEquiv δ))
    (he : ∀ z, ((e z).1.1 : A) = c * (z.1.1 : A) * c⁻¹)
    (eid : D.base.centralizer x ≃ₜ* twistedCentralizer θG x)
    (heid : ∀ z, (eid z : D.base.G) = z) :
    e ∘ twistedCentralizerEquiv P.baseEquiv θG (MonoidHom.id P.level.G) (fun _ => rfl) x ∘
        ((D.base.centralizerConj hγ hG hx hνx).trans eid) =
      twistedCentralizerEquiv P.upperEquiv θH θE P.upperEquiv_actionHom δ ∘
        D.twistedCentralizerConj hγ hH hδ hνδ := by
  have hn := ((kottwitzFixedPointCorrespondence P.level P.twist).1 _ _ c hc).1
  rw [P.upperEquiv_norm, P.upperEquiv_val, P.baseEquiv_val] at hn
  let a := P.groupMap (D.baseChange γ)
  let LG := P.linearMap (D.ambientExtend hG)
  let LH := P.linearMap hH
  have hbase (y y' : D.base.G) (hy : MulAut.conj hG (D.base.matrixUnit y) = D.base.matrixUnit y')
      (hνy : D.base.multiplier y' = D.base.multiplier y) :
      P.groupMap (D.baseChange y') = LG * P.groupMap (D.baseChange y) * LG⁻¹ := by
    refine P.groupMap_eq_of_conj ?_ ?_
    · rw [D.baseChange_matrixUnit, D.baseChange_matrixUnit, ← hy]
      simp only [MulAut.conj_apply, map_mul, map_inv]
    · rw [D.upper_multiplier_baseChange, D.upper_multiplier_baseChange, hνy]
  have hxA : P.groupMap (D.baseChange x) = LG * a * LG⁻¹ := hbase γ x hx hνx.symm
  have hδA : P.groupMap (D.norm δ) = LH * a * LH⁻¹ := by
    refine P.groupMap_eq_of_conj hδ.symm ?_
    rw [D.norm_multiplier, D.upper_multiplier_baseChange, hνδ]
  have hpq : (c * LG) * a * (c * LG)⁻¹ = LH * a * LH⁻¹ := by
    calc
      _ = c * (LG * a * LG⁻¹) * c⁻¹ := by group
      _ = _ := by rw [← hxA, ← hn, hδA]
  have hcomm : ∀ {s t : A}, Commute s a → Commute t a → Commute s t :=
    fun hs ht => P.commute_of_commute_groupMap (D.regular_baseChange hγ) hs ht
  funext z
  apply Subtype.ext
  apply Subtype.ext
  change ((e (twistedCentralizerEquiv P.baseEquiv θG (MonoidHom.id P.level.G) (fun _ => rfl) x
    (eid (D.base.centralizerConj hγ hG hx hνx z)))).1.1 : A) =
    P.groupMap (D.twistedCentralizerConj hγ hH hδ hνδ z).val
  rw [he]
  change c * P.groupMap (D.baseChange (eid (D.base.centralizerConj hγ hG hx hνx z) : D.base.G)) *
    c⁻¹ = _
  rw [heid]
  have hz : Commute (P.groupMap (D.baseChange z.val)) a := by
    have h : Commute z.val γ := Subgroup.mem_centralizer_singleton_iff.mp z.property
    exact (h.map D.baseChange).map P.groupMap
  have hzG : P.groupMap (D.baseChange (D.base.centralizerConj hγ hG hx hνx z).val) =
      LG * P.groupMap (D.baseChange z.val) * LG⁻¹ :=
    hbase z.val _ (D.base.centralizerConj_matrixUnit hγ hG hx hνx z).symm rfl
  have hzH : P.groupMap (D.twistedCentralizerConj hγ hH hδ hνδ z).val =
      LH * P.groupMap (D.baseChange z.val) * LH⁻¹ :=
    P.groupMap_eq_of_conj (D.twistedCentralizerConj_matrixUnit hγ hH hδ hνδ z) rfl
  rw [hzG, hzH]
  calc
    _ = (c * LG) * P.groupMap (D.baseChange z.val) * (c * LG)⁻¹ := by group
    _ = _ := conj_agree_of_commute_centralizer hpq hz hcomm

omit [NeZero n] in
private theorem indicator_comp_of_mem_iff {G H : Type*} (e : G → H) (K : Set G) (J : Set H)
    (he : ∀ x, e x ∈ J ↔ x ∈ K) :
    J.indicator (fun _ => (1 : ℂ)) ∘ e = K.indicator (fun _ => 1) := by
  funext x
  by_cases hx : x ∈ K
  · rw [Function.comp_apply, Set.indicator_of_mem ((he x).mpr hx), Set.indicator_of_mem hx]
  · rw [Function.comp_apply, Set.indicator_of_notMem (mt (he x).mp hx), Set.indicator_of_notMem hx]

local notation "fG" => Set.indicator (D.base.K.subgroup : Set D.base.G) (fun _ => (1 : ℂ))
local notation "fH" => Set.indicator (D.upper.K.subgroup : Set D.upper.G) (fun _ => (1 : ℂ))

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- On a corresponding pair, Kottwitz's comparison of unit orbital integrals, transported to
the two similitude groups, compares the orbital integrals of the two hyperspecial units for
quotient measures built from one Haar measure on the centralizer of `γ`. -/
theorem compare_regularUnitOrbitalIntegrals {γ : D.base.G} {X : Set D.base.G}
    {Y : Set D.upper.G} (hγ : D.base.IsRegularSemisimple γ) (x : X) (δ : Y)
    {c : A} (hc : P.level.correspondsThrough P.twist (P.baseEquiv x.val) (P.upperEquiv δ.val) c)
    (μG : Measure D.base.G) (μH : Measure D.upper.G) [IsHaarMeasure μG] [IsHaarMeasure μH]
    (hμG : μG (D.base.K.subgroup : Set D.base.G) = 1)
    (hμH : μH (D.upper.K.subgroup : Set D.upper.G) = 1)
    (oG : RegularOrbitalMeasures θG μG X) (oH : RegularOrbitalMeasures θH μH Y)
    (m : Measure (D.base.centralizer γ)) {hG : D.base.H} {hH : D.upper.H}
    (hx : MulAut.conj hG (D.base.matrixUnit γ) = D.base.matrixUnit x.val)
    (hνx : D.base.multiplier γ = D.base.multiplier x.val)
    (hδ : MulAut.conj hH (D.upper.matrixUnit (D.baseChange γ)) =
      D.upper.matrixUnit (D.norm δ.val))
    (hνδ : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ.val))
    (eid : D.base.centralizer x.val ≃ₜ* twistedCentralizer θG x.val)
    (heid : ∀ z, (eid z : D.base.G) = z)
    (hmG : oG.centralizer x = Measure.map ((D.base.centralizerConj hγ hG hx hνx).trans eid) m)
    (hmH : oH.centralizer δ = Measure.map (D.twistedCentralizerConj hγ hH hδ hνδ) m) :
    (Integrable (twistedOrbitFunction θG x.val fG) (oG.quotient x) ↔
      Integrable (twistedOrbitFunction θH δ.val fH) (oH.quotient δ)) ∧
    twistedOrbitalIntegral θG x.val (oG.quotient x) fG =
      twistedOrbitalIntegral θH δ.val (oH.quotient δ) fH := by
  let := P.locallyCompactSpace_level_GE
  let := P.secondCountableTopology_level_GE
  have ho := P.isOpen_level_KE
  have hUnit := kottwitzUnitOrbitalIntegral_eq P.level P.twist P.continuous_level_σ
    P.isCompact_level_KE ho
  obtain ⟨e, he, hMatching⟩ := hUnit.2.2.2.2.2 (P.baseEquiv x.val) (P.upperEquiv δ.val) c hc
  let θG' := MonoidHom.id P.level.G
  let : MeasurableSpace P.level.G := KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace P.level.GE := KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace (twistedCentralizer θG' (P.baseEquiv x.val)) :=
    KottwitzBorel.subgroupMeasurableSpace _
  let : MeasurableSpace (twistedCentralizer θE (P.upperEquiv δ.val)) :=
    KottwitzBorel.subgroupMeasurableSpace _
  let : BorelSpace P.level.G := ⟨rfl⟩
  let : BorelSpace P.level.GE := ⟨rfl⟩
  let : BorelSpace (twistedCentralizer θG' (P.baseEquiv x.val)) := ⟨rfl⟩
  let : BorelSpace (twistedCentralizer θE (P.upperEquiv δ.val)) := ⟨rfl⟩
  have hG' (z : D.base.G) : P.baseEquiv (θG z) = θG' (P.baseEquiv z) := rfl
  let eCG : twistedCentralizer θG x.val ≃ₜ* twistedCentralizer θG' (P.baseEquiv x.val) :=
    twistedCentralizerEquiv P.baseEquiv θG θG' hG' x.val
  let eCH : twistedCentralizer θH δ.val ≃ₜ* twistedCentralizer θE (P.upperEquiv δ.val) :=
    twistedCentralizerEquiv P.upperEquiv θH θE P.upperEquiv_actionHom δ.val
  let μG' := Measure.map P.baseEquiv μG
  let μH' := Measure.map P.upperEquiv μH
  let mG' := Measure.map eCG (oG.centralizer x)
  let mH' := Measure.map eCH (oH.centralizer δ)
  let eQG := twistedOrbitQuotientEquiv P.baseEquiv θG θG' hG' x.val
  let eQH := twistedOrbitQuotientEquiv P.upperEquiv θH θE P.upperEquiv_actionHom δ.val
  let νG' := Measure.map eQG (oG.quotient x)
  let νH' := Measure.map eQH (oH.quotient δ)
  let : μG'.IsHaarMeasure := P.baseEquiv.isHaarMeasure_map μG
  let : μH'.IsHaarMeasure := P.upperEquiv.isHaarMeasure_map μH
  let := oG.haar x
  let := oG.rightInvariant x
  let := oH.rightInvariant δ
  let : mG'.IsHaarMeasure := eCG.isHaarMeasure_map (oG.centralizer x)
  let : mG'.IsMulRightInvariant := isMulRightInvariant_map eCG (oG.centralizer x)
  let : mH'.IsMulRightInvariant := isMulRightInvariant_map eCH (oH.centralizer δ)
  have hGCompat : IsCompatible (twistedCentralizer θG' (P.baseEquiv x.val)) μG' mG' νG' :=
    isCompatible_map_equiv P.baseEquiv _ _ eCG (fun _ => rfl) eQG (fun _ => rfl)
      μG (oG.centralizer x) (oG.quotient x) (oG.compatible x)
  have hHCompat : IsCompatible (twistedCentralizer θE (P.upperEquiv δ.val)) μH' mH' νH' :=
    isCompatible_map_equiv P.upperEquiv _ _ eCH (fun _ => rfl) eQH (fun _ => rfl)
      μH (oH.centralizer δ) (oH.quotient δ) (oH.compatible δ)
  have heCG : Measurable (eCG : twistedCentralizer θG x.val →
      twistedCentralizer θG' (P.baseEquiv x.val)) := eCG.continuous.measurable
  have heCH : Measurable (eCH : twistedCentralizer θH δ.val →
      twistedCentralizer θE (P.upperEquiv δ.val)) := eCH.continuous.measurable
  have he' : Measurable (e : twistedCentralizer θG' (P.baseEquiv x.val) →
      twistedCentralizer θE (P.upperEquiv δ.val)) := e.continuous.measurable
  have hm : Measure.map e mG' = mH' := by
    have hsG : Measurable ((D.base.centralizerConj hγ hG hx hνx).trans eid :
        D.base.centralizer γ → twistedCentralizer θG x.val) :=
      ((D.base.centralizerConj hγ hG hx hνx).trans eid).continuous.measurable
    have hsH : Measurable (D.twistedCentralizerConj hγ hH hδ hνδ :
        D.base.centralizer γ → twistedCentralizer θH δ.val) :=
      (D.twistedCentralizerConj hγ hH hδ hνδ).continuous.measurable
    calc
      _ = Measure.map e (Measure.map eCG
          (Measure.map ((D.base.centralizerConj hγ hG hx hνx).trans eid) m)) :=
        congrArg (fun ν => Measure.map e (Measure.map eCG ν)) hmG
      _ = Measure.map (e ∘ eCG)
          (Measure.map ((D.base.centralizerConj hγ hG hx hνx).trans eid) m) :=
        Measure.map_map he' heCG
      _ = Measure.map ((e ∘ eCG) ∘ ((D.base.centralizerConj hγ hG hx hνx).trans eid)) m :=
        Measure.map_map (he'.comp heCG) hsG
      _ = Measure.map (eCH ∘ D.twistedCentralizerConj hγ hH hδ hνδ) m :=
        congrArg (fun g => Measure.map g m)
          (P.centralizer_transport hγ hx hνx hδ hνδ hc e he eid heid)
      _ = Measure.map eCH (Measure.map (D.twistedCentralizerConj hγ hH hδ hνδ) m) :=
        (Measure.map_map heCH hsH).symm
      _ = _ := congrArg (fun z => Measure.map eCH z) hmH.symm
  have hKG : μG' (P.level.K : Set P.level.G) = 1 := by
    have heG : Measurable (P.baseEquiv : D.base.G → P.level.G) :=
      P.baseEquiv.continuous.measurable
    change Measure.map P.baseEquiv μG _ = _
    rw [Measure.map_apply heG hUnit.2.1.measurableSet,
      show P.baseEquiv ⁻¹' (P.level.K : Set P.level.G) = D.base.K.subgroup from
        Set.ext P.baseEquiv_mem_level]
    exact hμG
  have hKH : μH' (P.level.KE : Set P.level.GE) = 1 := by
    have heH : Measurable (P.upperEquiv : D.upper.G → P.level.GE) :=
      P.upperEquiv.continuous.measurable
    change Measure.map P.upperEquiv μH _ = _
    rw [Measure.map_apply heH ho.measurableSet,
      show P.upperEquiv ⁻¹' (P.level.KE : Set P.level.GE) = D.upper.K.subgroup from
        Set.ext P.upperEquiv_mem_level]
    exact hμH
  let : (Measure.map e mG').IsMulRightInvariant := isMulRightInvariant_map e mG'
  have hHCompat' : IsCompatible (twistedCentralizer θE (P.upperEquiv δ.val)) μH'
      (Measure.map e mG') νH' := by
    convert hHCompat using 1
  have hMatch := hMatching μG' μH' mG' νG' νH' hGCompat hHCompat' hKG hKH
  have hOrd := integrable_and_twistedOrbitalIntegral_map_equiv P.baseEquiv θG θG' hG' x.val
    (oG.quotient x) ((P.level.K : Set P.level.G).indicator (fun _ => 1))
  have hTw := integrable_and_twistedOrbitalIntegral_map_equiv P.upperEquiv θH θE
    P.upperEquiv_actionHom δ.val (oH.quotient δ)
    ((P.level.KE : Set P.level.GE).indicator (fun _ => 1))
  have hfG : (P.level.K : Set P.level.G).indicator (fun _ => (1 : ℂ)) ∘ P.baseEquiv = fG :=
    indicator_comp_of_mem_iff P.baseEquiv _ _ P.baseEquiv_mem_level
  have hfH : (P.level.KE : Set P.level.GE).indicator (fun _ => (1 : ℂ)) ∘ P.upperEquiv = fH :=
    indicator_comp_of_mem_iff P.upperEquiv _ _ P.upperEquiv_mem_level
  have hM1 : Integrable (twistedOrbitFunction θG' (P.baseEquiv x.val)
      ((P.level.K : Set P.level.G).indicator (fun _ => (1 : ℂ)))) νG' ↔
      Integrable (twistedOrbitFunction θE (P.upperEquiv δ.val)
        ((P.level.KE : Set P.level.GE).indicator (fun _ => (1 : ℂ)))) νH' := hMatch.2.2.2
  have hM2 : twistedOrbitalIntegral θG' (P.baseEquiv x.val) νG'
      ((P.level.K : Set P.level.G).indicator (fun _ => (1 : ℂ))) =
      twistedOrbitalIntegral θE (P.upperEquiv δ.val) νH'
        ((P.level.KE : Set P.level.GE).indicator (fun _ => (1 : ℂ))) := hMatch.2.2.1
  have hO1 : Integrable (twistedOrbitFunction θG' (P.baseEquiv x.val)
      ((P.level.K : Set P.level.G).indicator (fun _ => (1 : ℂ)))) νG' ↔
      Integrable (twistedOrbitFunction θG x.val fG) (oG.quotient x) := by
    rw [← hfG]; exact hOrd.1
  have hO2 : twistedOrbitalIntegral θG' (P.baseEquiv x.val) νG'
      ((P.level.K : Set P.level.G).indicator (fun _ => (1 : ℂ))) =
      twistedOrbitalIntegral θG x.val (oG.quotient x) fG := by
    rw [← hfG]; exact hOrd.2
  have hT1 : Integrable (twistedOrbitFunction θE (P.upperEquiv δ.val)
      ((P.level.KE : Set P.level.GE).indicator (fun _ => (1 : ℂ)))) νH' ↔
      Integrable (twistedOrbitFunction θH δ.val fH) (oH.quotient δ) := by
    rw [← hfH]; exact hTw.1
  have hT2 : twistedOrbitalIntegral θE (P.upperEquiv δ.val) νH'
      ((P.level.KE : Set P.level.GE).indicator (fun _ => (1 : ℂ))) =
      twistedOrbitalIntegral θH δ.val (oH.quotient δ) fH := by
    rw [← hfH]; exact hTw.2
  exact ⟨hO1.symm.trans (hM1.trans hT1), hO2.symm.trans (hM2.trans hT2)⟩

end Topology

end FieldCompletedCoordinates

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
