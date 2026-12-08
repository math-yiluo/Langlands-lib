import Langlands.Representation.Shahidi.LeviJacquetStabilizationProof

/-! # Analytic Levi-stabilized Jacquet functionals -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory Whittaker RankinSelberg NormalizedIntertwining

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology

variable (m n : ℕ)
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))
  (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier

set_option maxHeartbeats 3000000 in
private theorem isLeviSourceJacquetFunctional_of_cell
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure] (s : ℂ)
    (J : glFunctionals ψ (m + 1 + n)
      ((T).shahidiSource ha hb s A.representation B.representation))
    (hcell : let σ := (T).shahidiTwistedPair s A.representation B.representation
      ∀ f : twoBlockCellSubmodule F m n (σ 0) (σ 1),
        J.val f.val = ∫ x, jacquetIntegrand m n ψ (pairFunctional ℓA.val ℓB.val)
          (twoBlockEval F m n (σ 0) (σ 1) f.val) x ∂μ) :
    (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ
      ℓA.val ℓB.val μ J.val := by
  let χA := (T).determinantComplexPower (m + 1) (s / 2)
  let χB := (T).determinantComplexPower (n + 1) (-(s / 2))
  let σA := twist χA A.representation
  let σB := twist χB B.representation
  let LA := twistFunctional _ _ _ (determinantComplexPower_upperUnipotent F (m + 1) (s / 2))
    A.representation ℓA
  let LB := twistFunctional _ _ _ (determinantComplexPower_upperUnipotent F (n + 1) (-(s / 2)))
    B.representation ℓB
  have hσA : IsSmooth σA := (isSmooth_twist_iff χA A.representation
    ((T).isOpen_ker_determinantComplexPower (m + 1) (s / 2))).mpr A.isSmooth
  have hσB : IsSmooth σB := (isSmooth_twist_iff χB B.representation
    ((T).isOpen_ker_determinantComplexPower (n + 1) (-(s / 2)))).mpr B.isSmooth
  let j : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n σA σB) := J
  have hjcell (f : twoBlockCellSubmodule F m n σA σB) :
      j.val f.val = ∫ x, jacquetIntegrand m n ψ (pairFunctional ℓA.val ℓB.val)
        (twoBlockEval F m n σA σB f.val) x ∂μ := hcell f
  have hline (hJ : j.val ≠ 0) (W : glFunctionals ψ (m + 1 + n) (twoBlockInduced F m n σA σB)) :
      ∃ a : ℂ, W = a • j := by
    let w : glFunctionals ψ (m + 1 + n)
        ((T).shahidiSource ha hb s A.representation B.representation) := W
    obtain ⟨a, ha'⟩ := ((T).shahidiInducedWhittakerMultiplicityOne m n ψ hψ
      A B A.representation B.representation hA hB s).1 J.val J.property hJ w.val w.property
    exact ⟨a, Subtype.ext ha'⟩
  exact (twoBlockJacquetStabilizes_of_agreesWithCell F m n σA σB ψ ℓA.val ℓB.val
    hσA hσB LA.property LB.property hℓA hℓB μ j hjcell hline).2

set_option maxHeartbeats 3500000 in
/-- The source Jacquet family with entire flat-section evaluations and a flat
section of value one gives the Levi-stabilized integral at every parameter. -/
theorem exists_analyticLeviSourceJacquet
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0) (μ : Measure Mat) [μ.IsAddHaarMeasure] :
    ∃ J : ∀ s : ℂ, glFunctionals ψ (m + 1 + n)
          ((T).shahidiSource ha hb s A.representation B.representation),
      (∀ s, (T).IsLeviSourceJacquetFunctional s A.representation B.representation ψ
        ℓA.val ℓB.val μ (J s).val) ∧
      (∀ f : ∀ s : ℂ, (T).ShahidiSourceSpace ha hb s A.representation B.representation,
        IsFlatShahidiSourceFamily m n A.representation B.representation f →
        ∀ s, AnalyticAt ℂ (fun z => (J z).val (f z)) s) ∧
      ∃ f : ∀ s : ℂ, (T).ShahidiSourceSpace ha hb s A.representation B.representation,
        IsFlatShahidiSourceFamily m n A.representation B.representation f ∧
        ∀ s, (J s).val (f s) = 1 := by
  have hTypeA : IsOfWhittakerType m (standardCharacter ψ m) A.representation :=
    isOfWhittakerType_of_isGeneric F hA
  have hTypeB : IsOfWhittakerType n (standardCharacter ψ n) B.representation :=
    isOfWhittakerType_of_isGeneric F hB
  have h := balancedShahidiJacquetAnalytic.{uF, uV}
  unfold BalancedShahidiJacquetAnalyticStatement at h
  obtain ⟨J, hcell, hhol, hnorm⟩ := h p F m n A B ψ hTypeA hTypeB ℓA ℓB hℓA hℓB μ
  exact ⟨J, fun s => isLeviSourceJacquetFunctional_of_cell F m n A B ψ ℓA ℓB
    hψ hA hB hℓA hℓB μ s (J s) (hcell s), hhol, hnorm⟩

private theorem mem_maximalCompact_rankCast {d e : ℕ} (h : d = e)
    {g : GeneralLinear d F.Carrier} (hg : g ∈ maximalCompact T d) :
    reindex (finCongr h) g ∈ maximalCompact T e := by
  subst e
  have he : reindex (finCongr (rfl : d = d)) g = g := by
    apply Units.ext
    ext i j
    rfl
  rw [he]
  exact hg

private theorem map_ndrec {ι Y : Type*} {V : ι → Type*} {i j : ι}
    (f : ∀ k, V k → Y) (v : V i) (h : i = j) :
    f j (Eq.ndrec v h) = f i v := by
  subst j
  rfl

private theorem ndrec_family {ι τ : Type*} {V : τ → Type*}
    (u : ι → τ) (v : ∀ i, V (u i)) {i j : ι} (h : i = j) :
    Eq.ndrec (v i) (congrArg u h) = v j := by
  subst j
  rfl

private theorem analyticAt_neg_flat {V : ℂ → Type*} {K W : Type*}
    (J : ∀ s, V s → ℂ) (ev : ∀ s, V s → K → W)
    (hJ : ∀ f : ∀ s, V s, (∀ s k, ev s (f s) k = ev 0 (f 0) k) →
      ∀ s, AnalyticAt ℂ (fun z => J z (f z)) s)
    (f : ∀ s, V (-s)) (hf : ∀ s k, ev (-s) (f s) k = ev (-0) (f 0) k) (s : ℂ) :
    AnalyticAt ℂ (fun z => J (-z) (f z)) s := by
  let g (z : ℂ) : V z := Eq.ndrec (f (-z)) (neg_neg z)
  have hg (z : ℂ) (k : K) : ev z (g z) k = ev 0 (g 0) k := by
    dsimp only [g]
    rw [map_ndrec ev, map_ndrec ev]
    exact (hf (-z) k).trans (congrArg (fun w : ℂ => ev (-w) (f w) k) neg_zero).symm
  have he (z : ℂ) : g (-z) = f z :=
    ndrec_family (fun y : ℂ => -y) f (neg_neg z)
  have hfun : (fun z => J (-z) (f z)) = (fun z => J z (g z)) ∘ (fun z : ℂ => -z) := by
    funext z
    exact congrArg (J (-z)) (he z).symm
  rw [hfun]
  exact (hJ g hg (-s)).comp analyticAt_id.neg

/-- A flat family in Shahidi's target has constant values on the maximal
compact subgroup. -/
def IsFlatShahidiTargetFamily
    (f : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation) : Prop :=
  ∀ (s : ℂ) (k : maximalCompact T (m + 1 + (n + 1))),
    (T).shahidiTargetEval ha hb s A.representation B.representation (f s) k.val =
      (T).shahidiTargetEval ha hb 0 A.representation B.representation (f 0) k.val

set_option maxHeartbeats 1500000 in
private theorem analyticAt_reversedSource_of_flatTarget
    (J : ∀ s : ℂ, glFunctionals ψ (n + 1 + m)
      ((T).shahidiSource hb ha s B.representation A.representation))
    (hhol : ∀ g : ∀ s : ℂ, (T).ShahidiSourceSpace hb ha s B.representation A.representation,
      IsFlatShahidiSourceFamily n m B.representation A.representation g →
      ∀ s, AnalyticAt ℂ (fun z => (J z).val (g z)) s)
    (f : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation)
    (hf : IsFlatShahidiTargetFamily F m n A B f) (s : ℂ) :
    AnalyticAt ℂ (fun z => (J (-z)).val
      ((T).shahidiTargetReversedSourceEquiv z A.representation B.representation (f z))) s := by
  let K := maximalCompact T (n + 1 + (m + 1))
  let ev (z : ℂ) (v : (T).ShahidiSourceSpace hb ha z B.representation A.representation)
      (k : K) := (T).shahidiSourceEval hb ha z B.representation A.representation v k.val
  refine analyticAt_neg_flat (fun z v => (J z).val v) ev hhol
    (fun z => (T).shahidiTargetReversedSourceEquiv z A.representation B.representation (f z))
    (fun z k => ?_) s
  let r := swapRank (m + 1) (n + 1) F.Carrier
  have hk : r k.val ∈ maximalCompact T (m + 1 + (n + 1)) :=
    mem_maximalCompact_rankCast F (Nat.add_comm (n + 1) (m + 1)) k.property
  exact hf z ⟨r k.val, hk⟩

set_option maxHeartbeats 3500000 in
/-- The swapped Levi integral gives a nonzero Whittaker functional with
entire values on target flat sections. -/
theorem exists_analyticLeviTargetJacquet
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0) (ν : AdditiveHaarMeasure F.Carrier) :
    ∃ J : ∀ s : ℂ, glFunctionals ψ (m + 1 + n)
          ((T).shahidiTarget ha hb s A.representation B.representation),
      (∀ s, (T).IsLeviTargetJacquetFunctional s A.representation B.representation ψ
        ℓA.val ℓB.val (rectangularMeasure ν (m + 1) (n + 1)) (J s).val) ∧
      (∀ s, (J s).val ≠ 0) ∧
      (∀ f : ∀ s : ℂ, (T).ShahidiTargetSpace ha hb s A.representation B.representation,
        IsFlatShahidiTargetFamily F m n A B f → ∀ s, AnalyticAt ℂ (fun z => (J z).val (f z)) s) := by
  let μ := rectangularMeasure ν (m + 1) (n + 1)
  obtain ⟨R, hR, hhol, _⟩ := exists_analyticLeviSourceJacquet F n m B A ψ ℓB ℓA
    hψ hB hA hℓB hℓA μ
  let L (s : ℂ) := (R (-s)).val.comp
    ((T).shahidiTargetReversedSourceEquiv s A.representation B.representation).toLinearMap
  have hL (s : ℂ) : (T).IsLeviTargetJacquetFunctional s A.representation B.representation
      ψ ℓA.val ℓB.val μ (L s) :=
    (T).isLeviTargetJacquetFunctional_of_reversedSource s A.representation B.representation
      ψ ℓA.val ℓB.val μ (R (-s)).val (hR (-s))
  have hW (s : ℂ) : L s ∈ glFunctionals ψ (m + 1 + n)
      ((T).shahidiTarget ha hb s A.representation B.representation) ∧ L s ≠ 0 := by
    have hst := (T).leviShahidiJacquetStabilization.{uF, uV} m n
    obtain ⟨_, J, hJ, hJW, hJ₀⟩ :=
      hst ψ hψ ν ν A B A.representation B.representation hA hB
        ℓA.val ℓA.property ℓB.val ℓB.property hℓA hℓB s
    have he : L s = J := by
      ext f
      exact HasActionStableIntegral.unique
        (leviJacquet_commonAdmissibleTruncations F (m + 1) (n + 1)) (hL s f) (hJ f)
    rw [he]
    exact ⟨hJW, hJ₀⟩
  exact ⟨fun s => ⟨L s, (hW s).1⟩, hL, fun s => (hW s).2,
    fun f hf s => analyticAt_reversedSource_of_flatTarget F m n A B ψ R hhol f hf s⟩

end Langlands.Shahidi
