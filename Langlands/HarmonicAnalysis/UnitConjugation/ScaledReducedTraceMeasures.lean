import Langlands.HarmonicAnalysis.UnitConjugation.ReducedTraceUnitHaar
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPi
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarTransport
import Langlands.HarmonicAnalysis.CharacterTransport

/-! # Self-dual unit measures of scaled reduced-trace forms on products of central simple algebras

Let `k` be a nonarchimedean local field, `Kᵢ / k` finite separable extensions and `Aᵢ` central
simple `Kᵢ`-algebras. For `c ∈ Kᵢ` the `k`-bilinear form `(X, Y) ↦ Tr_{Kᵢ/k}(c · Trd(X Y))`
(`scaledReducedTraceForm`) is symmetric, and nondegenerate when `c ≠ 0`. For a character `ψ`
of `k` its bicharacter `(Y, X) ↦ ψ(Tr_{Kᵢ/k}(c · Trd(Y X)))` is, by definition, the
reduced-trace bicharacter of `Aᵢ` for the character `t ↦ ψ(Tr_{Kᵢ/k}(c t))` of `Kᵢ`.

Consequently, if a `k`-algebra `C` with a bilinear form `B` is identified with `∏ᵢ Aᵢ` so that
`B` becomes the orthogonal sum of the forms `Tr_{Kᵢ/k}(cᵢ · Trd(X Y))` with `cᵢ ≠ 0`, then the
unit Haar measure of the self-dual measure of `B` corresponds to the product of the
reduced-trace unit Haar measures `reducedTraceUnitHaar Kᵢ Aᵢ ψᵢ`
(`map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar`). -/

noncomputable section

open MeasureTheory Langlands.CentralSimple

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u₁ u₂ u

section Form

variable (k : Type u₁) {K A : Type u} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra K A]
  [Algebra k A] [IsScalarTower k K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
  [IsSimpleRing A]

/-- The `k`-bilinear form `(X, Y) ↦ Tr_{K/k}(c · Trd(X Y))` on a central simple `K`-algebra. -/
def scaledReducedTraceForm (c : K) : LinearMap.BilinForm k A :=
  (LinearMap.mul k A).compr₂
    (Algebra.trace k K ∘ₗ LinearMap.mulLeft k c ∘ₗ (reducedTraceLinear K A).restrictScalars k)

theorem scaledReducedTraceForm_apply (c : K) (X Y : A) :
    scaledReducedTraceForm k c X Y = Algebra.trace k K (c * reducedTraceLinear K A (X * Y)) :=
  rfl

theorem scaledReducedTraceForm_isSymm (c : K) : (scaledReducedTraceForm k (A := A) c).IsSymm :=
  ⟨fun X Y => by
    rw [scaledReducedTraceForm_apply, scaledReducedTraceForm_apply]
    have h := (reducedTracePairing_isSymm (F := K) (A := A)).eq X Y
    simp only [reducedTracePairing_apply] at h
    rw [h]⟩

/-- For `c ≠ 0` and `K / k` finite separable the scaled reduced-trace form is nondegenerate. -/
theorem scaledReducedTraceForm_nondegenerate [FiniteDimensional k K] [Algebra.IsSeparable k K]
    {c : K} (hc : c ≠ 0) : (scaledReducedTraceForm k (A := A) c).Nondegenerate := by
  refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft
    (scaledReducedTraceForm_isSymm k (A := A) c).isRefl).2 fun X hX => ?_
  refine (reducedTracePairing_nondegenerate (F := K) (A := A)).1 X fun Y => ?_
  rw [reducedTracePairing_apply]
  have h2 : c * reducedTraceLinear K A (X * Y) = 0 := by
    refine (traceForm_nondegenerate k K).1 _ fun t => ?_
    have h := hX (t • Y)
    rw [scaledReducedTraceForm_apply, mul_smul_comm, map_smul, smul_eq_mul] at h
    rw [Algebra.traceForm_apply, ← h]
    ring_nf
  exact (mul_eq_zero.mp h2).resolve_left hc

end Form

section Measures

variable {k : Type u₁} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {C : Type*} [Ring C] [Algebra k C] [FiniteDimensional k C] [TopologicalSpace C]
  [IsModuleTopology k C] [IsTopologicalRing C] [LocallyCompactSpace C] [MeasurableSpace C]
  [BorelSpace C] [MeasurableSpace Cˣ] [BorelSpace Cˣ]
  {ι : Type u₂} [Fintype ι] [DecidableEq ι] {K : ι → Type u} [∀ i, Field (K i)]
  [∀ i, Algebra k (K i)] [∀ i, FiniteDimensional k (K i)] [∀ i, Algebra.IsSeparable k (K i)]
  [∀ i, TopologicalSpace (K i)] [∀ i, IsTopologicalRing (K i)] [∀ i, IsModuleTopology k (K i)]
  {A : ι → Type u} [∀ i, Ring (A i)] [∀ i, Algebra (K i) (A i)] [∀ i, Algebra k (A i)]
  [∀ i, IsScalarTower k (K i) (A i)] [∀ i, FiniteDimensional (K i) (A i)]
  [∀ i, Algebra.IsCentral (K i) (A i)] [∀ i, IsSimpleRing (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, IsModuleTopology k (A i)] [∀ i, IsTopologicalRing (A i)]
  [∀ i, LocallyCompactSpace (A i)] [∀ i, T2Space (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, MeasurableSpace (A i)ˣ] [∀ i, BorelSpace (A i)ˣ]
  [MeasurableSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, A i)ˣ]

/-- **Self-dual unit measures on a product of central simple algebras.** Let `e` identify a
`k`-algebra `C` with `∏ᵢ Aᵢ` so that the form `B` becomes the orthogonal sum of the forms
`Tr_{Kᵢ/k}(cᵢ · Trd(X Y))` with units `cᵢ`. Then the unit Haar measure of the self-dual measure
of `B`, carried to `∏ᵢ Aᵢˣ`, is the product of the reduced-trace unit Haar measures for the
characters `t ↦ ψ(Tr_{Kᵢ/k}(cᵢ t))`. -/
theorem map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar
    (ψ : UnitaryAdditiveCharacter k) (B : LinearMap.BilinForm k C) (e : C ≃ₐ[k] ∀ i, A i)
    (c : ∀ i, (K i)ˣ)
    (hB : ∀ a b, B a b = ∑ i, scaledReducedTraceForm k (c i : K i) (e a i) (e b i)) :
    ((unitHaarOfAdditive C (pairingSelfDualMeasure ψ B)).map
        (Units.map e.toRingEquiv.toMonoidHom)).map MulEquiv.piUnits =
      Measure.pi fun i => reducedTraceUnitHaar (K i) (A i) (ψ.tracePullback.scale (c i)) := by
  have : ∀ i, FiniteDimensional k (A i) := fun i => Module.Finite.trans (K i) (A i)
  have : ∀ i, SecondCountableTopology (A i) := fun i =>
    secondCountableTopology_of_finiteDimensional (F := k) (V := A i)
  have : BorelSpace (∀ i, A i) := Pi.borelSpace
  let B' : ∀ i, LinearMap.BilinForm k (A i) := fun i => scaledReducedTraceForm k (c i : K i)
  have hs' : ∀ i, (B' i).IsSymm := fun i => scaledReducedTraceForm_isSymm k _
  have hnd' : ∀ i, (B' i).Nondegenerate := fun i =>
    scaledReducedTraceForm_nondegenerate k (c i).ne_zero
  have hspi : (piBilinForm B').IsSymm := ⟨fun v v' => by
    rw [piBilinForm_apply, piBilinForm_apply]
    exact Finset.sum_congr rfl fun i _ => (hs' i).eq (v i) (v' i)⟩
  have hndpi : (piBilinForm B').Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hspi.isRefl).2 fun v hv => ?_
    funext i
    refine (hnd' i).1 (v i) fun y => ?_
    have h := hv (Pi.single i y)
    rw [piBilinForm_apply, Finset.sum_eq_single i (fun j _ hj => by
      rw [Pi.single_eq_of_ne hj, map_zero]) (fun hi => absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same] at h
    exact h
  have he : ∀ a b, piBilinForm B' (e a) (e b) = B a b := fun a b => by
    rw [piBilinForm_apply, hB]
  have hsB : B.IsSymm := ⟨fun a b => by
    rw [← he, ← he]
    exact hspi.eq _ _⟩
  have hndB : B.Nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hsB.isRefl).2 fun a ha => ?_
    have h0 : e a = 0 := hndpi.1 (e a) fun v => by
      obtain ⟨b, rfl⟩ := e.surjective v
      rw [he]
      exact ha b
    exact e.injective (h0.trans (map_zero e).symm)
  have hval := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := k) (A := C)
  have hvalpi := Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := k)
    (A := ∀ i, A i)
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hc' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have h1 := map_unitHaarOfAdditive_ringEquiv e.toRingEquiv hc hc' hval hvalpi
    (pairingSelfDualMeasure ψ B)
  have h2 := map_pairingSelfDualMeasure_of_isometry ψ B (piBilinForm B') hsB hndB
    e.toLinearEquiv he
  have : ∀ i, IsFiniteDimensionalOverLocalField k (A i) := fun i =>
    ⟨inferInstance, inferInstance⟩
  have : ∀ i, (pairingSelfDualMeasure ψ (B' i)).IsAddHaarMeasure := fun i =>
    isAddHaarMeasure_selfDualMeasure (isSelfDualBicharacter_pairingCharacter ψ (hs' i) (hnd' i))
  have : ∀ i, SigmaFinite (pairingSelfDualMeasure ψ (B' i)) := fun i => inferInstance
  have : ∀ i, SigmaFinite (unitHaarOfAdditive (A i) (pairingSelfDualMeasure ψ (B' i))) :=
    fun i => sigmaFinite_unitHaarOfAdditive
      (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := k)
        (A := A i)).measurableEmbedding _
  obtain ⟨hp, -⟩ := selfDualPi.{u₁, u₂, u, u} k
  obtain ⟨hp1, hp2⟩ := hp ι A
  have h3 := hp1 ψ B' hs' hnd'
  have h4 := hp2 (fun i => pairingSelfDualMeasure ψ (B' i))
  rw [h1]
  change (unitHaarOfAdditive (∀ i, A i)
    ((pairingSelfDualMeasure ψ B).map e.toLinearEquiv)).map MulEquiv.piUnits = _
  rw [h2, h3, h4]
  -- the factors agree by definition: both bicharacters are `ψ(Tr(cᵢ · Trd(Y X)))`
  congr 1

/-- **Self-dual unit measures through an intermediate isomorphism.** The unit Haar measure of
the self-dual measure of `B`, carried first to `C'` and then to `∏ᵢ Aᵢˣ`, is the product of the
reduced-trace unit Haar measures, when `B` is the orthogonal sum of the forms
`Tr_{Kᵢ/k}(cᵢ · Trd(X Y))` in the composite coordinates. -/
theorem map_map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar
    {C' : Type*} [Ring C'] [Algebra k C'] [TopologicalSpace C'] [IsModuleTopology k C']
    [MeasurableSpace C'ˣ] [BorelSpace C'ˣ]
    (ψ : UnitaryAdditiveCharacter k) (B : LinearMap.BilinForm k C) (e₀ : C ≃ₐ[k] C')
    (e : C' ≃ₐ[k] ∀ i, A i) (c : ∀ i, (K i)ˣ)
    (hB : ∀ a b, B a b = ∑ i, scaledReducedTraceForm k (c i : K i) (e (e₀ a) i) (e (e₀ b) i)) :
    (((unitHaarOfAdditive C (pairingSelfDualMeasure ψ B)).map
        (Units.map e₀.toRingEquiv.toMonoidHom)).map (Units.map e.toRingEquiv.toMonoidHom)).map
        MulEquiv.piUnits =
      Measure.pi fun i => reducedTraceUnitHaar (K i) (A i) (ψ.tracePullback.scale (c i)) := by
  have : FiniteDimensional k C' := Module.Finite.equiv e₀.toLinearEquiv
  have : ∀ i, FiniteDimensional k (A i) := fun i => Module.Finite.trans (K i) (A i)
  have : ContinuousAdd C' := IsModuleTopology.toContinuousAdd k C'
  have : ContinuousSMul k C' := IsModuleTopology.toContinuousSMul k C'
  have : ContinuousAdd C := IsModuleTopology.toContinuousAdd k C
  have : ContinuousSMul k C := IsModuleTopology.toContinuousSMul k C
  have hc₀ : Continuous e₀ := IsModuleTopology.continuous_of_linearMap e₀.toLinearMap
  have hc : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hm₀ : Measurable (Units.map e₀.toRingEquiv.toMonoidHom) :=
    (Units.continuous_map hc₀).measurable
  have hm : Measurable (Units.map e.toRingEquiv.toMonoidHom) :=
    (Units.continuous_map hc).measurable
  rw [Measure.map_map hm hm₀]
  have h := map_unitHaarOfAdditive_selfDual_eq_pi_reducedTraceUnitHaar ψ B (e₀.trans e) c hB
  convert h using 3
  funext u
  exact Units.ext rfl

end Measures

section ScalarRestriction

variable {k F V : Type*} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Field F]
  [Algebra k F] [FiniteDimensional k F] [Algebra.IsSeparable k F] [TopologicalSpace F]
  [IsModuleTopology k F] [AddCommGroup V] [Module k V] [Module F V] [TopologicalSpace V]
  [MeasurableSpace V]

/-- **Self-dual measures under restriction of scalars.** If the `k`-form `B` on `V` is the
trace `Tr_{F/k}` of an `F`-form `B'` on `V`, then the self-dual measure of `B` for `ψ` is the
self-dual measure of `B'` for the trace pullback of `ψ` to `F`: both are the self-dual measure
of the bicharacter `(Y, X) ↦ ψ(Tr_{F/k}(B'(Y, X)))`. -/
theorem pairingSelfDualMeasure_eq_tracePullback (ψ : UnitaryAdditiveCharacter k)
    (B : LinearMap.BilinForm k V) (B' : LinearMap.BilinForm F V)
    (hB : ∀ x y, B x y = Algebra.trace k F (B' x y)) :
    pairingSelfDualMeasure ψ B = pairingSelfDualMeasure ψ.tracePullback B' := by
  unfold pairingSelfDualMeasure
  congr 1
  funext x y
  rw [pairingCharacter_apply, pairingCharacter_apply, UnitaryAdditiveCharacter.tracePullback_apply,
    hB]

end ScalarRestriction

section SigmaFinite

/-- The reduced-trace unit Haar measure of a central simple algebra over a nonarchimedean
local field is σ-finite. -/
theorem sigmaFinite_reducedTraceUnitHaar (F A : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A] [TopologicalSpace A]
    [IsModuleTopology F A] [IsTopologicalRing A] [LocallyCompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    (ψ : UnitaryAdditiveCharacter F) : SigmaFinite (reducedTraceUnitHaar F A ψ) := by
  have : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional (F := F) (V := A)
  have := reducedTraceSelfDualMeasure_isAddHaarMeasure F A ψ
  have : SigmaFinite (reducedTraceSelfDualMeasure F A ψ) := inferInstance
  exact sigmaFinite_unitHaarOfAdditive
    (Langlands.BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).measurableEmbedding
    (reducedTraceSelfDualMeasure F A ψ)

end SigmaFinite

end Langlands.HarmonicAnalysis.UnitConjugation
