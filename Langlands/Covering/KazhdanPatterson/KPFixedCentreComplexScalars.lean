import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarAverage
import Langlands.BaseChange.CentralTestNorm

/-! # Scalar coordinates for the full centre over a complex place -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
open KTheory NumberField BaseChange Covering.GenuineAutomorphic TraceFormula QuotientIntegration
open Langlands.GeneralLinear
open NormalizedTwoCocycle.Extension (projection projection_surjective inl sectionMap)
open _root_.MeasureTheory _root_.MeasureTheory.Measure _root_.Topology
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {v : InfinitePlace K} (hv : v.IsComplex)
  {r n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => Langlands.GeneralLinear r F
local notation "G" => Langlands.GeneralLinear r ℂ
local notation "S" => C.datum.localCocycle w
local notation "E" => (S).Extension
local notation "Z" => Subgroup.center E
local notation "A" => rootsOfUnity n K
local notation "e" => splitEquiv hv C
local notation "q" => kpComplexPlaceLinearEquiv hv r

private theorem split_scalar_central (b : A) (a : Fˣ) :
    (e).symm (b, scalar a) ∈ Z := by
  apply Subgroup.mem_center_iff.mpr
  intro y
  apply (e).injective
  rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
  exact Prod.ext (mul_comm _ _) (Matrix.GeneralLinearGroup.scalar_commute a _).symm

/-- The coefficient and the split scalar evaluated at a positive power. -/
def centrePower : A × Fˣ →* Z where
  toFun x := ⟨(e).symm (x.1, scalar (x.2 ^ n)), split_scalar_central hv C _ _⟩
  map_one' := by
    apply Subtype.ext
    change (e).symm (1, scalar ((1 : Fˣ) ^ n)) = 1
    rw [one_pow, map_one]
    exact map_one _
  map_mul' x y := by
    apply Subtype.ext
    change (e).symm (x.1 * y.1, scalar ((x.2 * y.2) ^ n)) =
      (e).symm (x.1, scalar (x.2 ^ n)) * (e).symm (y.1, scalar (y.2 ^ n))
    rw [mul_pow, map_mul, ← map_mul (e).symm]
    rfl

local notation "β" => centrePower hv C

theorem centrePower_projection (x : A × Fˣ) :
    projection S (β x).val = scalar (x.2 ^ n) := rfl

theorem centrePower_eq (b : A) (a : Fˣ) :
    (β (b,a)).val = inl S b * sectionMap S (scalar a) ^ n := by
  apply (e).injective
  change e ((e).symm (b, scalar (a ^ n))) = _
  have he : e (inl S b) = (b,1) := WeilHilbertSymbol.kpComplexPlaceCoverEquiv_inl _ _ _ _ _ _ _ _ _ _
  rw [MulEquiv.apply_symm_apply, map_mul, he, map_pow (e)]
  apply Prod.ext
  · change b = b * (e (sectionMap S (scalar a))).1 ^ n
    rw [show (e (sectionMap S (scalar a))).1 ^ n = 1 from
      Subtype.ext (e (sectionMap S (scalar a))).1.property, mul_one]
  · change scalar (a ^ n) = (1 : L) * scalar a ^ n
    rw [one_mul, map_pow]

include hv in
private theorem exists_unit_root (a : Fˣ) : ∃ b : Fˣ, b ^ n = a := by
  let i : Fˣ ≃* ℂˣ := Units.mapEquiv (InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).toMulEquiv
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (i a : ℂ) (NeZero.pos n)
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at hb
    exact (i a).ne_zero hb.symm
  refine ⟨i.symm (Units.mk0 b hb0), i.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact Units.ext hb

theorem centrePower_surjective : Function.Surjective (β) := by
  intro z
  have hc : (e z.val).2 ∈ Subgroup.center L := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have h := congrArg (e) (Subgroup.mem_center_iff.mp z.property ((e).symm (1,y)))
    rw [map_mul, map_mul, MulEquiv.apply_symm_apply] at h
    exact congrArg Prod.snd h
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hc
  obtain ⟨a,ha⟩ := hc
  obtain ⟨u,hu⟩ := exists_unit_root hv (n := n) a
  refine ⟨((e z.val).1,u), Subtype.ext ?_⟩
  change (e).symm ((e z.val).1,scalar (u ^ n)) = z.val
  rw [hu]
  exact (e).symm_apply_eq.mpr (Prod.ext rfl ha)

private local instance : TopologicalSpace E := C.topology w
private local instance : IsTopologicalGroup E := C.group w

private theorem continuous_split : Continuous (fun g : L => (e).symm (1,g)) := by
  let j : G →* E := (e).symm.toMonoidHom.comp ((MonoidHom.inr A L).comp (q).symm.toMonoidHom)
  have hj (b : G) : projection S (j b) = (q).symm b := rfl
  have hc : Continuous j := continuous_lift_of_isLocalHomeomorph (C.proj w)
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (S).ker_projection_le_center ((S).ker_projection_pow n (fun a => Subtype.ext a.property))
    (q).symm.toMonoidHom (linearModel hv r).symm.continuous j hj
  convert hc.comp (linearModel hv r).continuous using 1
  funext g
  change (e).symm (1,g) = (e).symm (1,(q).symm (q g))
  rw [MulEquiv.symm_apply_apply]

section Discrete
variable [TopologicalSpace (rootsOfUnity n K)] [DiscreteTopology (rootsOfUnity n K)]

theorem continuous_centrePower : Continuous (β) := by
  apply Continuous.subtype_mk
  have hb : Continuous (fun x : A × Fˣ => (e).symm (x.1,1)) :=
    (continuous_of_discreteTopology (f := fun b : A => (e).symm (b,1))).comp continuous_fst
  have ha := (continuous_split hv C).comp
    (scalarContinuous.continuous.comp ((continuous_snd (X := A) (Y := Fˣ)).pow n))
  convert hb.mul ha using 1
  funext x
  change (e).symm (x.1,scalar (x.2 ^ n)) = (e).symm (x.1,1) * (e).symm (1,scalar (x.2 ^ n))
  rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

include hv in
omit [NumberField K] in
theorem proper_completion : ProperSpace v.Completion := by
  let i := InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv
  constructor
  intro x s
  convert i.toHomeomorph.isProperMap.isCompact_preimage (isCompact_closedBall (i x) s) using 1
  ext y
  simp [Metric.mem_closedBall]

theorem proper_centrePower (hr : 0 < r) : IsProperMap (β) := by
  have := proper_completion hv
  have : T2Space F := inferInstanceAs (T2Space v.Completion)
  have := t2Space_of_group_local_homeomorph (C.proj w)
  have hp : Continuous (fun z : Z => projection S z.val) := (C.proj w).continuous.comp continuous_subtype_val
  refine isProperMap_of_comp_of_t2 (continuous_centrePower hv C) hp ?_
  exact (isClosedEmbedding_scalar (R := F) hr).isProperMap.comp
    ((@proper_units_pow v.Completion _ _ n (NeZero.pos n)).comp isProperMap_snd_of_compactSpace)

end Discrete

variable [MeasurableSpace (placeCompletion K (.inr v))ˣ] [BorelSpace (placeCompletion K (.inr v))ˣ]
  [MeasurableSpace (Subgroup.center (C.datum.localCocycle (.inr v)).Extension)]
  [BorelSpace (Subgroup.center (C.datum.localCocycle (.inr v)).Extension)]

/-- Choose Haar measure on the whole local centre by pushing forward probability
Haar on the roots of unity times a prescribed Haar measure on the units. -/
theorem exists_centreMeasure (hr : 0 < r) (μ : Measure Fˣ) [μ.IsHaarMeasure] :
    ∃ p : Measure Z, p.IsHaarMeasure ∧ ∀ (φ : Z → ℂ) (ψ : Fˣ → ℂ), Continuous φ → Continuous ψ →
      (∀ b a, φ (β (b,a)) = ψ a) → (∫ z, φ z ∂p) = ∫ a, ψ a ∂μ := by
  let : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  borelize (↥(rootsOfUnity n K))
  let η := haarMeasure (⟨⟨Set.univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts A)
  have hη : η Set.univ = 1 := haarMeasure_self
  have := proper_completion hv
  have : SecondCountableTopology v.Completionˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have : SecondCountableTopology Fˣ := inferInstanceAs (SecondCountableTopology v.Completionˣ)
  have : LocallyCompactSpace Fˣ := inferInstanceAs (LocallyCompactSpace v.Completionˣ)
  have hp := proper_centrePower hv C hr
  have ht : Filter.Tendsto (β) (Filter.cocompact (A × Fˣ)) (Filter.cocompact Z) := by
    simp_rw [Filter.hasBasis_cocompact.tendsto_right_iff, ← Set.mem_preimage,
      Filter.eventually_mem_set, Set.preimage_compl]
    exact fun _ h => (hp.isCompact_preimage h).compl_mem_cocompact
  refine ⟨(η.prod μ).map (β), isHaarMeasure_map (η.prod μ) (β) hp.continuous
    (centrePower_surjective hv C) ht, ?_⟩
  intro φ ψ hφ hψ he
  rw [integral_map hp.continuous.measurable.aemeasurable hφ.aestronglyMeasurable]
  have hs : (η.prod μ).map Prod.snd = μ := by rw [map_snd_prod, hη, one_smul]
  calc
    _ = ∫ x : A × Fˣ, ψ x.2 ∂η.prod μ := integral_congr_ae (Filter.Eventually.of_forall fun x => he x.1 x.2)
    _ = ∫ a, ψ a ∂(η.prod μ).map Prod.snd :=
      (integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable).symm
    _ = _ := by rw [hs]

end Langlands.KazhdanPatterson.KPArchRadial.ComplexPlace
