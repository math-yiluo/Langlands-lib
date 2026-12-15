import Langlands.BaseChange.Unitary.SimilitudeNormFibreExistence
import Langlands.BaseChange.Unitary.SimilitudeFiniteNormalizationProof
import Langlands.BaseChange.Unitary.SimilitudeRealCyclicChartProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance
import Langlands.BaseChange.Unitary.SimilitudeNormParameter
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations
import Langlands.BaseChange.Unitary.SimilitudePositiveCentreNormProof
import Langlands.BaseChange.Unitary.SimilitudeTwistedStableConjugator
import Langlands.Global.AdelicGroupProductNaturality
import Langlands.TraceFormula.RestrictedTensor.Tail

/-! # Existence of an adelic stable norm from finite local data -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 130000
set_option maxRecDepth 4000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory NumberField Filter Topology MeasureTheory
open _root_.Algebra
open Langlands.GroupScheme Langlands.TraceFormula Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

section Glue

variable {k : Type} [Field k] [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "V" => Langlands.Global.FinitePlace k
local notation "π" => finiteTensorProjection k G

/-- The compact product level realizes every family of level points. -/
theorem SimilitudeTensorLevel.exists_of_level {S : Finset V} (U : SimilitudeTensorLevel k G S)
    (x : ∀ v : V, PlaceGroupPoints k G (.inr v)) (hx : ∀ v, x v ∈ U.level v) :
    ∃ a : FiniteAdelicGroupPoints k G, ∀ v, π v a = x v := by
  classical
  let E := fun a : FiniteAdelicGroupPoints k G => fun v : V => π v a
  have hc := (U.compactProduct.image (show Continuous E from
    continuous_pi fun v => (π v).continuous)).isClosed
  let t := fun (s : Finset V) (v : V) => if v ∈ s then x v else 1
  have ht : Tendsto t atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro v
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_ge_atTop ({v} : Finset V)] with s hs
    exact ite_eq_left (hs (Finset.mem_singleton_self v))
  suffices h : x ∈ E '' {a : FiniteAdelicGroupPoints k G | ∀ v, π v a ∈ U.level v} by
    obtain ⟨a, _, ha⟩ := h
    exact ⟨a, congrFun ha⟩
  apply hc.mem_of_tendsto ht
  filter_upwards with s
  let q : ∀ i, PlaceGroupPoints k G i := Sum.rec (fun _ => 1) (t s)
  obtain ⟨b, hb⟩ := exists_atPlace_eq_of_eventually_one k G q (by
    filter_upwards [(s.image (Sum.inr : V → Place k)).eventually_cofinite_notMem] with i hi
    cases i with
    | inl w => rfl
    | inr v => exact ite_eq_right (fun hv => hi (Finset.mem_image_of_mem _ hv)))
  have he (v : V) : π v (finite k G b) = t s v := by
    rw [finiteTensorProjection_finite]
    exact hb _
  refine ⟨finite k G b, fun v => ?_, funext he⟩
  rw [he]
  unfold t
  split
  · exact hx _
  · exact (U.level v).one_mem

/-- A family integral almost everywhere and any infinite component give an adele. -/
theorem SimilitudeTensorLevel.exists_of_eventually_level {S : Finset V}
    (U : SimilitudeTensorLevel k G S) (x : ∀ v : V, PlaceGroupPoints k G (.inr v))
    (hx : ∀ᶠ v in cofinite, x v ∈ U.level v) (a : InfiniteAdelicGroupPoints k G) :
    ∃ b : AdelicGroupPoints k G, infinite k G b = a ∧ ∀ v, atPlace k G (.inr v) b = x v := by
  classical
  let y := fun v => if x v ∈ U.level v then x v else 1
  obtain ⟨c, hc⟩ := U.exists_of_level y (by
    intro v
    unfold y
    split
    · assumption
    · exact (U.level v).one_mem)
  let q : ∀ i, PlaceGroupPoints k G i := Sum.rec (fun w => InfiniteAdelicGroupPoints.atPlace k G w a) x
  have hq := isAdelicFamily_of_eventually_eq k G q (pair k G a c) (by
    filter_upwards [hx] with v hv
    rw [← finiteTensorProjection_finite, finite_pair, hc]
    exact (ite_eq_left hv).symm)
  refine ⟨glue k G q hq, ?_, fun v => atPlace_glue k G q hq (.inr v)⟩
  apply (InfiniteAdelicGroupPoints.completions k G).injective
  funext w
  change InfiniteAdelicGroupPoints.atPlace k G w (infinite k G (glue k G q hq)) = _
  rw [← atInfinitePlace_eq_atPlace_infinite]
  exact atPlace_glue k G q hq (.inl w)

end Glue

section Cyclic

open Fin.NatCast

private theorem prod_single {I X : Type} [DecidableEq I] [Group X] (x : X) (j : I)
    (L : List I) (hn : L.Nodup) (hj : j ∈ L) :
    (L.map (fun i => if i = j then x else 1)).prod = x := by
  induction L with
  | nil => simp at hj
  | cons i L ih =>
    obtain ⟨hi, hL⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons]
    by_cases h : i = j
    · subst i
      rw [ite_eq_left rfl, List.prod_eq_one, mul_one]
      intro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact ite_eq_right (by rintro rfl; contradiction)
    · rw [ite_eq_right h, one_mul]
      exact ih hL ((List.mem_cons.mp hj).resolve_left (Ne.symm h))

private theorem cyclicCoordinates_iterate {Y X : Type} [Group Y] [Group X] {m : ℕ} [NeZero m]
    (θ : Y →* Y) (p : Fin m → Y →* X)
    (h : ∀ i y, p i (θ y) = p (finRotate m i) y)
    (r : ℕ) (i : Fin m) (y : Y) :
    p i ((θ^[r]) y) = p (i + ((r : ℕ) : Fin m)) y := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', h, ih, finRotate_apply, Nat.cast_succ]
    rw [add_right_comm i 1 _, add_assoc]

private theorem cyclic_lift {Y X : Type} [Group Y] [Group X] [TopologicalSpace X]
    [TopologicalSpace Y] {m : ℕ} [NeZero m]
    (θ : Y →* Y) (j : X →* Y) (κ : Y ≃ₜ* (Fin m → X))
    (hrot : ∀ y i, κ (θ y) i = κ y (finRotate m i)) (hj : ∀ x i, κ (j x) i = x) (x : X) :
    ∃ y, similitudeOrderedNorm θ m y = j x := by
  let y := κ.symm (fun i => if i = 0 then x else 1)
  let p := fun i : Fin m => (Pi.evalMonoidHom (fun _ : Fin m => X) i).comp κ.toMonoidHom
  have h (i : Fin m) (z : Y) : p i (θ z) = p (finRotate m i) z := hrot z i
  refine ⟨y, κ.injective (funext fun i => ?_)⟩
  rw [hj]
  change p i (similitudeOrderedNorm θ m y) = x
  have hrange : (List.finRange m).map Fin.val = List.range m := by simp
  rw [similitudeOrderedNorm, map_list_prod, List.map_map, ← hrange]
  have he (r : Fin m) : p (i + (r.val : Fin m)) y = if r = -i then x else 1 := by
    rw [Fin.cast_val_eq_self]
    change κ (κ.symm _) _ = _
    simp only [ContinuousMulEquiv.apply_symm_apply, add_eq_zero_iff_neg_eq, eq_comm (a := -i)]
  simp only [List.map_map, Function.comp_def, cyclicCoordinates_iterate θ p h, he]
  exact prod_single x (-i) _ (List.nodup_finRange _) (List.mem_finRange _)

end Cyclic

/-- A nonzero orbital integral forces the test to be nonzero somewhere on the orbit. -/
theorem SimilitudeLocalOrbitalMeasures.exists_ne_zero_of_value_ne_zero
    {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] {mu : Measure X} {θ : X →* X}
    (m : SimilitudeLocalOrbitalMeasures θ mu) {x : X} {f : X → ℂ} (h : m.value f x ≠ 0) :
    ∃ z, IsTwistedConjugate ⊤ θ x z ∧ f z ≠ 0 := by
  by_contra! hzero
  have he : twistedOrbitFunction θ x f = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact hzero _ ⟨a, trivial, rfl⟩
  apply h
  unfold SimilitudeLocalOrbitalMeasures.value twistedOrbitalIntegral
  rw [he]
  simp

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open _root_.Algebra
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

local notation "V" => Langlands.Global.FinitePlace k
local notation "A" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "θ" => (H).affinePointsTarget (τ).asIso.hom A
local notation "Θ" => (adelicAut k τ).toMonoidHom
local notation "diag" => (G).affinePointsTarget j A

private theorem lift_at_infinity (c : SimilitudeGlobalArchimedeanCharts D)
    (x : AdelicGroupPoints k G) :
    ∃ b : InfiniteAdelicGroupPoints k H, ∀ y : AdelicGroupPoints k H, infinite k H y = b →
      ∀ v : NumberField.InfinitePlace k, IsSimilitudeStableNorm (k := k) (F := v.Completion) j τ l
        (atPlace k G (.inl v) x) (atPlace k H (.inl v) y) := by
  let : NeZero l := ⟨D.cyclic.pos.ne'⟩
  obtain ⟨κ, hrot, hj, _, _⟩ := similitudeRealCyclicChart D c
  obtain ⟨b, hb⟩ := cyclic_lift θ diag κ hrot hj (infinite k G x)
  refine ⟨b, fun y hy v => ?_⟩
  have he : infinite k H (similitudeOrderedNorm Θ l y) =
      infinite k H (AdelicGroupPoints.map k G H j x) := by
    have h := similitudeOrderedNorm_map (infinite k H).toMonoidHom (T := Θ) (S := θ)
      (infinite_map' (τ).asIso.hom) l y
    change infinite k H _ = similitudeOrderedNorm θ l (infinite k H y) at h
    rw [h, hy, hb, infinite_map']
  have hn := congrArg (InfiniteAdelicGroupPoints.atPlace k H v) he
  rw [← atInfinitePlace_eq_atPlace_infinite, ← atInfinitePlace_eq_atPlace_infinite] at hn
  change atPlace k H (.inl v) (similitudeOrderedNorm Θ l y) =
    atPlace k H (.inl v) (AdelicGroupPoints.map k G H j x) at hn
  have hp : atPlace k H (.inl v) (similitudeOrderedNorm Θ l y) =
      similitudeOrderedNorm ((H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inl v))) l
        (atPlace k H (.inl v) y) :=
    similitudeOrderedNorm_map (atPlace k H (.inl v)).toMonoidHom (T := Θ)
      (S := (H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inl v)))
      (atPlace_map k H (τ).asIso.hom (.inl v)) l y
  rw [hp, atPlace_map] at hn
  unfold IsSimilitudeStableNorm
  exact hn ▸ SimilitudeStablyConjugate.refl _

/-- The nonzero normalized sums supply the integral representatives needed
for gluing local norm data. -/
theorem similitudeNormFibreExistence : SimilitudeNormFibreExistence D := by
  classical
  intro S U W f φ away t g hg
  let P := fun (v : V) (z : PlaceGroupPoints k H (.inr v)) =>
    IsSimilitudeStableNorm (k := k) (F := FiniteCompletion k v) j τ l
      (atPlace k G (.inr v) (rational k G g)) z
  have hlevel : ∀ᶠ v in cofinite, ∃ z ∈ W.level v, P v z := by
    obtain ⟨_, b, R, hR, h⟩ := similitudeFiniteNormalization D (similitudeBaseTraceNormalization D) t g hg
    obtain ⟨t', _, _, hu⟩ := h R (Finset.Subset.refl _)
    filter_upwards [R.eventually_cofinite_notMem] with v hv
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((hu v hv).2.trans_ne one_ne_zero)
    obtain ⟨z, hz, hne⟩ := (t'.twistedMeasures v).exists_ne_zero_of_value_ne_zero hi
    have hτ : (τ) ^ l = 1 := by
      rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
    refine ⟨z, ?_, isSimilitudeStableNorm_of_twistedConjugate j τ l hτ _ ((b v).mem_fibre i) hz⟩
    by_contra hn
    exact hne ((φ.unitAway v (fun h => hv (hR h)) z).trans (Set.indicator_of_notMem hn _))
  refine ⟨hlevel, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩ v
    exact ⟨_, hy.2 v⟩
  intro hp
  have hchoose (v : V) : ∃ z, P v z ∧ ((∃ w ∈ W.level v, P v w) → z ∈ W.level v) := by
    by_cases h : ∃ w ∈ W.level v, P v w
    · obtain ⟨w, hw, hP⟩ := h
      exact ⟨w, hP, fun _ => hw⟩
    obtain ⟨z, hz⟩ := hp v
    exact ⟨z, hz, fun hw => (h hw).elim⟩
  choose z hz hz' using hchoose
  obtain ⟨a, ha⟩ := lift_at_infinity D c (rational k G g)
  obtain ⟨y, hy, hy'⟩ := W.exists_of_eventually_level z (hlevel.mono hz') a
  have hf (v : V) : P v (atPlace k H (.inr v) y) := by rw [hy']; exact hz v
  have hm := ((similitudePositiveCentreNorm D).2 _ _ (ha y hy) hf).mp (rationalNormOne k G g).property
  exact ⟨⟨y, hm⟩, ha y hy, hf⟩

end Langlands.BaseChange.Unitary
