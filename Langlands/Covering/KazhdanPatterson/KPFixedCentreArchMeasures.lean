import Langlands.Covering.KazhdanPatterson.KPFixedCentreArchAverage

/-! # Rescaling the central measures of a restricted tensor -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 3500000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain Filter
open scoped Classical NNReal RestrictedProduct

section Rescale
variable {ι : Type} {G : ι → Type} [∀ w, Group (G w)]
  [∀ w, MeasurableSpace (Subgroup.center (G w))]
  {p q : ∀ w, Measure (Subgroup.center (G w))} {z : ℂ}

/-- The total scalar for a finite change of measures on the local centres. -/
def CentreRescaling (p q : ∀ w, Measure (Subgroup.center (G w))) (z : ℂ) : Prop :=
  ∃ a : ι → ℝ≥0, (∀ w, 0 < a w) ∧ (∀ᶠ w in cofinite, a w = 1) ∧
    (∀ w, q w = a w • p w) ∧ z = ∏ᶠ w, (a w : ℂ)

theorem exists_centreRescaling [∀ w, TopologicalSpace (G w)] [∀ w, IsTopologicalGroup (G w)]
    [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)] [∀ w, SecondCountableTopology (G w)]
    [∀ w, BorelSpace (Subgroup.center (G w))] [∀ w, (p w).IsHaarMeasure] [∀ w, (q w).IsHaarMeasure]
    (h : ∀ᶠ w in cofinite, q w = p w) : ∃ z, CentreRescaling p q z := by
  have hl (w : ι) : LocallyCompactSpace (Subgroup.center (G w)) := by
    have hZ : IsClosed (Subgroup.center (G w) : Set (G w)) := by
      rw [Subgroup.coe_center, ← Set.centralizer_univ]
      exact Set.isClosed_centralizer _
    exact hZ.locallyCompactSpace
  have hs (w : ι) : SecondCountableTopology (Subgroup.center (G w)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  refine ⟨_,fun w => haarScalarFactor (q w) (p w),fun w => haarScalarFactor_pos_of_isHaarMeasure _ _,
    ?_,fun w => isMulLeftInvariant_eq_smul _ _,rfl⟩
  filter_upwards [h] with w hw
  have self (m : Measure (Subgroup.center (G w))) [m.IsHaarMeasure] (hm : m = p w) :
      haarScalarFactor m (p w) = 1 := by
    subst m
    exact haarScalarFactor_self _
  exact self _ hw

theorem CentreRescaling.ne_zero (h : CentreRescaling p q z) : z ≠ 0 := by
  obtain ⟨a,ha,_,_,rfl⟩ := h
  exact finprod_ne_zero fun w => by exact_mod_cast (ha w).ne'

theorem CentreRescaling.eventually_eq (h : CentreRescaling p q z) : ∀ᶠ w in cofinite, q w = p w := by
  obtain ⟨a,_,ha,he,_⟩ := h
  filter_upwards [ha] with w hw
  rw [he w, hw, one_smul]

theorem CentreRescaling.product (h : CentreRescaling p q z) (η : ∀ w, Subgroup.center (G w) →* ℂˣ)
    (u : ∀ w, G w → ℂ) (x : ∀ w, G w)
    (hu : ∀ᶠ w in cofinite, centerAverage (p w) (η w) (u w) (x w) = 1) :
    (∏ᶠ w, centerAverage (q w) (η w) (u w) (x w)) =
      z * ∏ᶠ w, centerAverage (p w) (η w) (u w) (x w) := by
  obtain ⟨a,_,ha,he,rfl⟩ := h
  have he' : ∀ᶠ w in cofinite, (a w : ℂ) = 1 := ha.mono fun w hw => by simp [hw]
  rw [← finprod_mul_distrib (eventually_cofinite.mp he') (eventually_cofinite.mp hu)]
  apply finprod_congr
  intro w
  rw [he w,centerAverage,centerAverage,integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end Rescale

private theorem normalizedSplit_div {Y P M : Type*} [Group Y] [TopologicalSpace Y] [Group P]
    [TopologicalSpace P] [MeasurableSpace P] [Group M] [TopologicalSpace M]
    (e : Y ≃ₜ* P × M) (α : Measure P) (t z : ℂ) (k : Y → ℂ) :
    kpTraceNormalizedSplit e α (t / z) k = fun m => z * kpTraceNormalizedSplit e α t k m := by
  funext m
  have he : (t / z)⁻¹ = z * t⁻¹ := by rw [inv_div,div_eq_mul_inv]
  simp only [kpTraceNormalizedSplit,kpTraceSplitAverage,he,mul_assoc]
  exact integral_const_mul _ _

private theorem central_mul {G : Type} [Group G] [MeasurableSpace (Subgroup.center G)]
    (ρ : Measure (Subgroup.center G)) (ψ : Subgroup.center G →* ℂˣ) (z : ℂ) (k : G → ℂ) (x : G) :
    centerAverage ρ ψ (fun y => z * k y) x = z * centerAverage ρ ψ k x := by
  simp only [centerAverage,mul_assoc]
  exact integral_const_mul _ _

namespace KPTraceCoverData
open GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula GeneralLinear
open AdelicBlockDeterminantCharacter KPArchRadial
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "O" => kpNumberFieldIntegralRings (K := K)

/-- With the total scalar divided out of the old denominator, all central
factorizations and character data persist under finite rescaling. -/
theorem RealizesRestrictedTensor.rescale
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p q : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t z : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ) (hz : CentreRescaling p q z) :
    C.RealizesRestrictedTensor α ν ρ m q b (t / z) χ Ω ψ := by
  obtain ⟨hc,hψ,hΩ,hξ,hη,h⟩ := h
  refine ⟨hc,hψ,hΩ,hξ,hη,fun f u hu => ?_⟩
  obtain ⟨hf,hf',hk,hk',hε,hpair⟩ := h f u hu
  dsimp only [kpTraceAdelicCoverTest] at hε hpair ⊢
  rw [normalizedSplit_div]
  refine ⟨hf,hf',continuous_const.mul hk,hk'.mul_left (f := fun _ => z),?_,hpair.1,?_,?_⟩
  · intro a g
    dsimp only
    rw [hε a g,mul_left_comm]
  · intro a
    rw [central_mul,hpair.2.1 a]
    symm
    apply hz.product (kpTraceCoverRestriction D Ω) u a
    filter_upwards [a.eventually,hpair.2.2,eventually_kpNumberFieldTamePlaces (K := K) n,
      eventually_adelicTameLinearLevel_eq (K := K) n (r+1)] with w ha hw ht he
    have hi := ((D).mem_liftedLevel_iff w _).mp ha |>.2
    rw [he] at hi
    exact (hw.2 _ (determinant_mem_unitSubgroup (O w) hi)).trans
      (kpTraceTailUnit_on_level D C.ε.val w ht _ ha)
  · filter_upwards [hpair.2.2,hz.eventually_eq] with w hw he
    rw [he]
    exact hw

/-- Simultaneous choices for all characters, with the power normalization
at every infinite place and with a single pair of global constants. -/
theorem exists_archRestrictedTensor [IsTotallyComplex K]
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [BorelSpace (Subgroup.center H)] [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    [BorelSpace (Subgroup.center M)] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] (ρ : Measure (Subgroup.center M)) [ρ.IsHaarMeasure] :
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (q : ∀ w : V, Measure (Subgroup.center (B w)))
      (b t : ℂ), (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (q w).IsHaarMeasure) ∧ b ≠ 0 ∧ t ≠ 0 ∧
      HasArchCentreMeasures C m q ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
        (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
        ∃ ψ, C.RealizesRestrictedTensor α ν ρ m q b t χ Ω ψ := by
  obtain ⟨_,_,_,hb,hb',hb'',_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨m,p,b,t,hm,hp,hb₀,ht₀,h⟩ := C.exists_realizesRestrictedTensor α ν ρ
  obtain ⟨q,hq,harch,he⟩ := exists_archCentreMeasures C m p
  have hfin : ∀ᶠ w : V in cofinite, w ∉ Set.range Sum.inr := (Set.finite_range _).compl_mem_cofinite
  have heq : ∀ᶠ w in cofinite, q w = p w := by
    filter_upwards [hfin] with w hw
    cases w with
    | inl v => exact he v
    | inr v => exact (hw ⟨v,rfl⟩).elim
  obtain ⟨z,hz⟩ := exists_centreRescaling heq
  refine ⟨m,q,b,t / z,hm,hq,hb₀,div_ne_zero ht₀ hz.ne_zero,harch,fun χ Ω hc hχ => ?_⟩
  obtain ⟨ψ,hψ⟩ := h χ Ω hc hχ
  exact ⟨ψ,hψ.rescale C hz⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
