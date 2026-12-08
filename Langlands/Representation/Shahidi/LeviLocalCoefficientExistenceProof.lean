import Langlands.Representation.Shahidi.LeviCoefficientTargetChart
import Langlands.Representation.Shahidi.LeviCoefficientRefinedProduct
import Langlands.Representation.Shahidi.LeviCoefficientRatio
import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedCancellation
import Langlands.Representation.NormalizedIntertwining.TemperedNonvanishing

/-! # Existence of the local coefficient for the Levi-stabilized Jacquet integrals -/

noncomputable section

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory RankinSelberg NormalizedIntertwining Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

section Models

variable (m n : ℕ)
  (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "ha" => Nat.succ_pos m
local notation "hb" => Nat.succ_pos n
local notation "D" => twoBlocks (m + 1) (n + 1) ha hb
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "πAB" => Classification.twoBlockFactors ha hb A B
local notation "activeSource" => fun s : ℂ => adjacentSlice (0 : Fin 2) (fun _ => s)
local notation "Es" => balancedShahidiSourceEquiv T ha hb A B

private abbrev SourceModel (s : ℂ) :=
  (T).ShahidiSourceSpace ha hb s A.representation B.representation

private abbrev TargetModel (s : ℂ) :=
  (T).ShahidiTargetSpace ha hb s A.representation B.representation

private def sourceFlatSection (v : induced T D πAB 0) (s : ℂ) : SourceModel m n A B s :=
  Es s (extendParameter v (balancedTwoBlockParameter s))

set_option maxHeartbeats 2500000 in
private theorem exists_sourceFlatSection_seed (f : ∀ s, SourceModel m n A B s)
    (hf : IsFlatShahidiSourceFamily m n A.representation B.representation f) :
    ∃ v : induced T D πAB 0, ∀ s, sourceFlatSection m n A B v s = f s := by
  let v₀ := (Es 0).symm (f 0)
  let v : induced T D πAB 0 := extendParameter v₀ 0
  refine ⟨v, fun s => ?_⟩
  let t := balancedTwoBlockParameter s
  have hv : extendParameter v t = extendParameter v₀ t := by
    exact compactRestriction_injective («T» := T) (B := D) (π := πAB) t
      ((compactRestriction_extendParameter v t).trans
        ((compactRestriction_extendParameter v₀ 0).trans
          (compactRestriction_extendParameter v₀ t).symm))
  have hv₀ : Es 0 v₀ = f 0 := (Es 0).apply_symm_apply _
  apply (Es s).symm.injective
  change (Es s).symm (Es s (extendParameter v t)) = (Es s).symm (f s)
  rw [(Es s).symm_apply_apply, hv]
  apply compactRestriction_injective («T» := T) (B := D) (π := πAB) t
  funext k
  apply (balancedShahidiSourceTensorEquiv T ha hb A B s).injective
  change balancedShahidiSourceTensorEquiv T ha hb A B s
      (inducedEval (extendParameter v₀ t) k.val) =
    balancedShahidiSourceTensorEquiv T ha hb A B s (inducedEval ((Es s).symm (f s)) k.val)
  rw [← balancedShahidiSourceEquiv_eval, ← balancedShahidiSourceEquiv_eval, (Es s).apply_symm_apply]
  have h := balancedShahidiSourceEval_flat T ha hb A B s 0 v₀ k.val
  rw [iwasawaTwist_of_mem _ k.property, Units.val_one, one_smul, hv₀] at h
  exact h.trans (hf s k).symm

variable (ψ : UnitaryAdditiveCharacter F.Carrier)

private theorem comp_mem_functionals {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N : Subgroup G} {θ : N →* ℂˣ} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (L : functionals N θ σ) (M : Representation.IntertwiningMap ρ σ) :
    L.val.comp M.toLinearMap ∈ functionals N θ ρ := by
  intro u v
  change L.val (M (ρ u.val v)) = (θ u : ℂ) * L.val (M v)
  rw [M.isIntertwining]
  exact L.property u (M v)

private theorem composite_apply_of_whittaker_line {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {N : Subgroup G} {θ : N →* ℂˣ} {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (J : functionals N θ ρ) (L : functionals N θ σ) (M : Representation.IntertwiningMap ρ σ)
    (v₀ : V) (hv₀ : J.val v₀ = 1)
    (hline : ∀ K ∈ functionals N θ ρ, ∃ a : ℂ, K = a • J.val) (v : V) :
    L.val (M v) = L.val (M v₀) * J.val v := by
  obtain ⟨a, h⟩ := hline (L.val.comp M.toLinearMap) (comp_mem_functionals L M)
  have he (w : V) : L.val (M w) = a * J.val w := LinearMap.congr_fun h w
  rw [he v, he v₀, hv₀, mul_one]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2000000 in
private theorem targetComposite_at_normalizedSource
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (s : ℂ)
    (W : Representation.IntertwiningMap
      ((T).shahidiSource ha hb s A.representation B.representation)
      ((T).shahidiTarget ha hb s A.representation B.representation))
    (J : glFunctionals ψ (m + 1 + n)
      ((T).shahidiSource ha hb s A.representation B.representation))
    (J' : glFunctionals ψ (m + 1 + n)
      ((T).shahidiTarget ha hb s A.representation B.representation))
    (f₀ : SourceModel m n A B s) (hf₀ : J.val f₀ = 1) (f : SourceModel m n A B s) :
    J'.val (W f) = J'.val (W f₀) * J.val f := by
  have hJ : J.val ≠ 0 := by
    intro h
    simp [h] at hf₀
  have hline := ((T).shahidiInducedWhittakerMultiplicityOne m n ψ hψ
    A B A.representation B.representation hA hB s).1 J.val J.property hJ
  exact composite_apply_of_whittaker_line (N := upperUnipotent (m + 1 + (n + 1)) F.Carrier)
    (θ := standardCharacter ψ (m + 1 + n))
    (ρ := (T).shahidiSource ha hb s A.representation B.representation)
    (σ := (T).shahidiTarget ha hb s A.representation B.representation) J J' W f₀ hf₀ hline f

private theorem exists_scalar_block_character {r : ℕ}
    (A₁ : SmoothRep.{0, uF, uV} ℂ (GeneralLinear r F.Carrier))
    (hi : A₁.IsIrreducible) (hd : A₁.IsAdmissible) :
    ∃ ω : F.Carrierˣ →* ℂˣ,
      Classification.HasScalarCharacter A₁.representation GeneralLinear.scalar ω := by
  let := (T).generalLinearTopologicalGroup r
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter A₁.representation hd hi
  exact ⟨χ.comp scalarToCenter, fun z v => hχ (scalarToCenter z) v⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 6000000 in
/-- With one chosen pair of nonzero inducing Whittaker forms, the local
coefficient is the reciprocal of the scalar induced by the intertwiner
between the two Levi-stabilized Whittaker lines. -/
theorem exists_leviShahidiLocalCoefficientFor
    (hψ : (T).additiveConductor ψ = 0)
    (hA : IsGeneric ψ m A.representation) (hB : IsGeneric ψ n B.representation)
    (ℓA : glFunctionals ψ m A.representation) (ℓB : glFunctionals ψ n B.representation)
    (hℓA : ℓA.val ≠ 0) (hℓB : ℓB.val ≠ 0)
    (ν νJ νJ' : AdditiveHaarMeasure F.Carrier) :
    ∃ R : RatFunc ℂ, (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      (rectangularMeasure ν (n + 1) (m + 1)) (rectangularMeasure νJ (n + 1) (m + 1))
      (rectangularMeasure νJ' (m + 1) (n + 1)) ℓA.val ℓB.val R := by
  let := ν.isAddHaar
  let μJ := rectangularMeasure νJ (n + 1) (m + 1)
  let μJ' := rectangularMeasure νJ' (m + 1) (n + 1)
  obtain ⟨J, hJ, _, f, hflat, hf⟩ := exists_analyticLeviSourceJacquet F m n A B ψ ℓA ℓB
    hψ hA hB hℓA hℓB μJ
  obtain ⟨J', hJ', hJ'₀, hhol⟩ := exists_analyticLeviTargetJacquet F m n A B ψ ℓA ℓB
    hψ hA hB hℓA hℓB νJ'
  obtain ⟨v, hv⟩ := exists_sourceFlatSection_seed m n A B f hflat
  let f₀ := sourceFlatSection m n A B v
  have hf₀ (s : ℂ) : (J s).val (f₀ s) = 1 :=
    (congrArg (J s).val (hv s)).trans (hf s)
  have hπ (i : Fin 2) :
      (πAB i).IsIrreducible ∧ (πAB i).IsAdmissible := by
    fin_cases i
    · exact ⟨hA.1, hA.2.1⟩
    · exact ⟨hB.1, hB.2.1⟩
  choose ω hω using fun i : Fin 2 => exists_scalar_block_character (πAB i) (hπ i).1 (hπ i).2
  let sgn : ℂ := (ω 0 (-1) : ℂ) ^ (n + 1)
  have hν : SigmaFinite ν.measure := inferInstance
  obtain ⟨P, hP⟩ := Unnormalized.exists_unnormalizedPresentation_positive F (m := m + 1 + n)
    D τ πAB ν.measure hπ
  obtain ⟨c, hc⟩ := twoBlockIntertwinerPresentation_on_halfPlane ha hb A B ν P hP
  obtain ⟨r, hr, hirr⟩ := exists_irreducible_shahidiTarget m n A B ψ hA hB c
  let s₀ : ℂ := r
  have hs₀ : c < s₀.re := hr
  have hP₀ : ∃ t : Unit → ℂ, P.IsRegularAt (adjacentSlice (0 : Fin 2) t) :=
    ⟨fun _ => s₀, (hc s₀ hs₀).1⟩
  let Q := P.adjacentSliceRestriction hP₀
  let U := unsignedActiveIntertwiner ha hb A B ω P
  let d (s : ℂ) := P.denAt (activeSource s)
  have hregular := exists_regular_balancedTargetFlatJacquet m n A B ψ ℓA.val ℓB.val μJ'
    (fun s => (J' s).val) hJ' hhol
  obtain ⟨b, hb'⟩ := exists_regular_activeIntertwinerJacquetNumerator m n A B
    (fun s => (J' s).val) hregular P hP₀ v
  have hbval (s : ℂ) : (J' s).val (U s (f₀ s)) =
      (sgn⁻¹ * (d s)⁻¹) * regularEval T b (fun _ => s) := by
    change (J' s).val (unsignedActiveIntertwiner ha hb A B ω P s
      (Es s (extendParameter v (balancedTwoBlockParameter s)))) = _
    rw [unsignedActiveIntertwiner_apply_flat, map_smul, smul_eq_mul, hb' s]
  have he (s : ℂ) (g : SourceModel m n A B s) :
      (J' s).val (U s g) = (J' s).val (U s (f₀ s)) * (J s).val g :=
    targetComposite_at_normalizedSource m n A B ψ hψ hA hB s (U s) (J s) (J' s)
      (f₀ s) (hf₀ s) g
  have hb₀ : regularEval T b (fun _ => s₀) ≠ 0 := by
    let L := balancedIntertwinerOfActive ha hb A B s₀ (P.value (activeSource s₀))
    have hL : L ≠ 0 :=
      TemperedStrict.intertwiningIntegral_ne_zero F D τ ν.measure πAB (fun i => (hπ i).1)
        (balancedTwoBlockParameter s₀) (A := L) (hc s₀ hs₀).2
    have hU : U s₀ ≠ 0 := unsignedBalancedIntertwiner_ne_zero ha hb A B ω s₀ L hL
    let := hirr
    have hsurj : Function.Surjective (U s₀) :=
      (Representation.IsIrreducible.surjective_or_eq_zero (U s₀)).resolve_right hU
    intro hbz
    apply hJ'₀ s₀
    apply LinearMap.ext
    intro w
    obtain ⟨g, rfl⟩ := hsurj w
    change (J' s₀).val (U s₀ g) = 0
    have hzero : (J' s₀).val (U s₀ (f₀ s₀)) = 0 :=
      (hbval s₀).trans (by rw [hbz, mul_zero])
    exact (he s₀ g).trans (by rw [hzero, zero_mul])
  let a : RegularFunction T Unit := algebraMap ℂ (RegularFunction T Unit) sgn * Q.den
  have haval (s : ℂ) : regularEval T a (fun _ => s) = sgn * d s := by
    change regularEval T (algebraMap ℂ (RegularFunction T Unit) sgn * Q.den) (fun _ => s) = _
    rw [regularEval_mul, regularEval_algebraMap]
    exact congrArg (sgn * ·) (P.adjacentSliceRestriction_denAt hP₀ (fun _ => s))
  have ha₀ : regularEval T a (fun _ => s₀) ≠ 0 := by
    rw [haval]
    exact mul_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (hc s₀ hs₀).1
  obtain ⟨R, c', hc'⟩ := exists_rational_regularRatio T a b ⟨_, ha₀⟩ ⟨_, hb₀⟩
  refine ⟨R, max c c', fun s hs => ?_⟩
  have hsI := (le_max_left c c').trans_lt hs
  have hsR := (le_max_right c c').trans_lt hs
  obtain ⟨hRden, hR₀, hRval⟩ := hc' s hsR
  refine ⟨hRden, ⟨(T).shahidiSourceEval ha hb s A.representation B.representation (f₀ s),
    ⟨_, rfl⟩, (J s).val (f₀ s), hJ s (f₀ s), by rw [hf₀]; exact one_ne_zero⟩, ?_⟩
  rintro _ ⟨g, rfl⟩
  let Ag (k : GeneralLinear (m + 1 + (n + 1)) F.Carrier) := pairFlip.symm
    ((T).shahidiTargetEval ha hb s A.representation B.representation (U s g) k)
  have hAg : HasIntertwiningIntegral (m + 1) (n + 1)
      (pairRepresentation ha hb A.representation B.representation) (rectangularMeasure ν (n + 1) (m + 1))
      ((T).shahidiSourceEval ha hb s A.representation B.representation g) Ag :=
    hasIntertwiningIntegral_unsignedBalancedIntertwiner ha hb A B ω ν hν hω s (hc s hsI).2 g
  refine ⟨hR₀, Ag, (J s).val g, (J' s).val (U s g), hAg, hJ s g, ?_, ?_⟩
  · unfold HasLeviSwappedJacquetIntegral
    change HasActionStableIntegral _ μJ'
      (swappedJacquetIntegrand m n ψ (pairFunctional ℓA.val ℓB.val)
        (fun k => pairFlip.symm ((T).shahidiTargetEval ha hb s A.representation B.representation (U s g) k)))
      ((J' s).val (U s g))
    rw [swappedJacquetIntegrand_pairFlip_symm]
    exact hJ' s (U s g)
  · have hratio :
        RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality s) R =
          sgn * d s / regularEval T b (fun _ => s) :=
      hRval.trans (congrArg (fun a => a / regularEval T b (fun _ => s)) (haval s))
    have hinv : (sgn⁻¹ * (d s)⁻¹) * regularEval T b (fun _ => s) =
        (RatFunc.eval (RingHom.id ℂ) (spectralPoint (T).residueCardinality s) R)⁻¹ := by
      rw [hratio]
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      ring
    exact (he s g).trans (congrArg (fun x => x * (J s).val g) ((hbval s).trans hinv))

set_option maxHeartbeats 1500000 in
private theorem isLeviShahidiLocalCoefficientFor_smul
    (μ μJ : Measure (Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier))
    (μJ' : Measure (Matrix (Fin (m + 1)) (Fin (n + 1)) F.Carrier))
    (ℓA : A →ₗ[ℂ] ℂ) (ℓB : B →ₗ[ℂ] ℂ) (R : RatFunc ℂ) (a b : ℂ)
    (ha₀ : a ≠ 0) (hb₀ : b ≠ 0)
    (h : (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      μ μJ μJ' ℓA ℓB R) :
    (T).IsLeviShahidiLocalCoefficientFor A.representation B.representation ψ
      μ μJ μJ' (a • ℓA) (b • ℓB) R := by
  let ℓ := pairFunctional ℓA ℓB
  have hsource {g z} (hg : HasLeviJacquetIntegral m n ψ ℓ μJ g z) :
      HasLeviJacquetIntegral m n ψ ((a * b) • ℓ) μJ g ((a * b) * z) := by
    apply HasActionStableIntegral.congr (HasActionStableIntegral.smul hg (a * b))
    intro x
    simp only [Pi.smul_apply, jacquetIntegrand_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  have htarget {g z} (hg : HasLeviSwappedJacquetIntegral m n ψ ℓ μJ' g z) :
      HasLeviSwappedJacquetIntegral m n ψ ((a * b) • ℓ) μJ' g ((a * b) * z) := by
    apply HasActionStableIntegral.congr (HasActionStableIntegral.smul hg (a * b))
    intro x
    simp only [Pi.smul_apply, swappedJacquetIntegrand_apply, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c, hc⟩ := h
  unfold PadicField.TopologicalData.IsLeviShahidiLocalCoefficientFor
  simp only [pairFunctional_smul_left, pairFunctional_smul_right, smul_smul]
  rw [mul_comm b a]
  refine ⟨c, fun s hs => ?_⟩
  obtain ⟨hden, ⟨g, hg, z, hz, hz₀⟩, hrel⟩ := hc s hs
  refine ⟨hden, ⟨g, hg, (a * b) * z, hsource hz, mul_ne_zero (mul_ne_zero ha₀ hb₀) hz₀⟩, ?_⟩
  intro v hv
  obtain ⟨hc₀, Av, Z, Z', hA, hZ, hZ', hEq⟩ := hrel v hv
  refine ⟨hc₀, Av, (a * b) * Z, (a * b) * Z', hA, hsource hZ, htarget hZ', ?_⟩
  rw [hEq]
  ring

end Models

end Langlands.Shahidi

namespace Langlands.PadicField.TopologicalData

open GeneralLinear Whittaker Shahidi MeasureTheory

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

set_option maxHeartbeats 2500000 in
/-- The local coefficient exists for the Levi-stabilized Jacquet integrals
and is common to all nonzero inducing Whittaker forms. -/
theorem leviShahidiLocalCoefficientExistence (m n : ℕ) :
    T.LeviShahidiLocalCoefficientExistenceStatement.{uF, uV} m n := by
  rw [eq_canonicalTopologicalData T]
  intro ψ hψ ν νJ νJ' V₁ V₂ _ _ _ _ π₁ π₂ h₁ h₂
  let T₀ := F.canonicalTopologicalData
  let := T₀.topology
  let A := SmoothRep.of π₁ h₁.2.1.1
  let B := SmoothRep.of π₂ h₂.2.1.1
  obtain ⟨ℓA, hℓA⟩ := h₁.2.2
  obtain ⟨ℓB, hℓB⟩ := h₂.2.2
  obtain ⟨R, hR⟩ := exists_leviShahidiLocalCoefficientFor m n A B ψ hψ h₁ h₂ ℓA ℓB hℓA hℓB
    ν νJ νJ'
  refine ⟨R, ⟨ℓA.val, ℓA.property, ℓB.val, ℓB.property, hℓA, hℓB⟩, ?_⟩
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hℓ₁₀ hℓ₂₀
  obtain ⟨a, ha⟩ := (multiplicityOne p inferInstance F m V₁ ψ π₁ h₁.2.1 h₁.1
    ℓA ⟨ℓ₁, hℓ₁⟩ hℓA).exists
  obtain ⟨b, hb⟩ := (multiplicityOne p inferInstance F n V₂ ψ π₂ h₂.2.1 h₂.1
    ℓB ⟨ℓ₂, hℓ₂⟩ hℓB).exists
  have ha' : ℓ₁ = a • ℓA.val := congrArg Subtype.val ha
  have hb' : ℓ₂ = b • ℓB.val := congrArg Subtype.val hb
  have ha₀ : a ≠ 0 := by
    intro h
    exact hℓ₁₀ (by rw [ha', h, zero_smul])
  have hb₀ : b ≠ 0 := by
    intro h
    exact hℓ₂₀ (by rw [hb', h, zero_smul])
  rw [ha', hb']
  exact isLeviShahidiLocalCoefficientFor_smul m n A B ψ _ _ _ ℓA.val ℓB.val R a b ha₀ hb₀ hR

end Langlands.PadicField.TopologicalData
