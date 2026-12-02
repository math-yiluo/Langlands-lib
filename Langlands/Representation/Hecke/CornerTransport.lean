import Langlands.Representation.Character.Basic
import Langlands.Representation.Hecke.CornerAction
import Langlands.Representation.Character.CornerTrace

/-!
# Transport of Hecke algebras and characters along an isomorphism of groups

Let `e : G ≃ₜ* H` be an isomorphism of topological groups that carries a Haar measure `μ` of
`G` to a Haar measure `ν` of `H`. Pullback of functions along `e` is compatible with the
integrated action of test functions, with the distribution character, and with convolution.
For compact open subgroups `K ≤ G` and `L ≤ H` that correspond under `e`, it is an isomorphism
of the Hecke algebras of bi-invariant functions.
-/

noncomputable section

namespace Langlands.Hecke

open HarmonicAnalysis MeasureTheory MeasureTheory.Measure

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The integrated action of the pullback of a test function along a measure-preserving
isomorphism of topological groups, on the pulled back representation. -/
theorem integratedAction_pullback (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts ν]
    (he : MeasurePreserving e μ ν) (ρ : Representation ℂ H V) (hρ : IsSmooth ρ)
    (hρG : IsSmooth (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat H) (v : V) :
    integratedAction μ (ρ.comp e.toMonoidHom) hρG (TestFunction.pullback e.toHomeomorph f) v =
      integratedAction ν ρ hρ f v := by
  rw [integratedAction_apply, integratedAction_apply]
  have heq : ((actionIntegrand ρ hρ f v).comp e he.measurable) =
      actionIntegrand (ρ.comp e.toMonoidHom) hρG (TestFunction.pullback e.toHomeomorph f) v := by
    ext g
    rfl
  rw [← heq]
  exact AlgebraicIntegral.integral_comp_measurePreserving _ _ he

/-- Pullback along a measure-preserving isomorphism of topological groups commutes with
convolution. -/
theorem pullback_convolution (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    (he : MeasurePreserving e μ ν) (f g : SchwartzBruhat H) :
    TestFunction.pullback e.toHomeomorph (TestFunction.convolution ν f g) =
      TestFunction.convolution μ (TestFunction.pullback e.toHomeomorph f)
        (TestFunction.pullback e.toHomeomorph g) := by
  ext x
  change (∫ z, f z * g (z⁻¹ * e x) ∂ν) = ∫ y, f (e y) * g (e (y⁻¹ * x)) ∂μ
  rw [← he.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z => f z * g (z⁻¹ * e x))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  change f (e y) * g ((e y)⁻¹ * e x) = f (e y) * g (e (y⁻¹ * x))
  rw [map_mul, map_inv]

namespace HeckeAlgebra.Corner

variable (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  (L : OpenSubgroup H) (hL : IsCompact (L : Set H))

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] in
/-- Pullback along `e` maps `L`-bi-invariant functions on `H` to `K`-bi-invariant functions on
`G` when `K` is the preimage of `L`. -/
theorem pullback_mem_biInvariant (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    {f : SchwartzBruhat H} (hf : f ∈ TestFunction.biInvariant L.toSubgroup L.toSubgroup) :
    TestFunction.pullback e.toHomeomorph f ∈
      TestFunction.biInvariant K.toSubgroup K.toSubgroup := by
  refine ⟨fun k x => ?_, fun k x => ?_⟩
  · change f (e ((k : G) * x)) = f (e x)
    rw [map_mul]
    exact hf.1 ⟨e k, (hKL k).mp k.property⟩ (e x)
  · change f (e (x * (k : G))) = f (e x)
    rw [map_mul]
    exact hf.2 ⟨e k, (hKL k).mp k.property⟩ (e x)

variable [μ.IsHaarMeasure] [ν.IsHaarMeasure]

/-- Pullback along `e` as a linear map between the Hecke algebras of `L ≤ H` and of its
preimage `K ≤ G`. -/
def pullbackLinear (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L) :
    Corner ν L hL →ₗ[ℂ] Corner μ K hK where
  toFun f := ⟨TestFunction.pullback e.toHomeomorph (toHeckeAlgebra ν L hL f),
    pullback_mem_biInvariant e K L hKL f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pullbackLinear_apply (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L) (f : Corner ν L hL) (x : G) :
    pullbackLinear e μ ν K hK L hL hKL f x = f (e x) := rfl

/-- Pullback along a measure-preserving isomorphism `e` of topological groups, as a
homomorphism from the Hecke algebra of `L ≤ H` to the Hecke algebra of the preimage `K ≤ G`
of `L`. -/
def pullback (he : MeasurePreserving e μ ν) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L) :
    Corner ν L hL →ₐ[ℂ] Corner μ K hK :=
  AlgHom.ofLinearMap (pullbackLinear e μ ν K hK L hL hKL)
    (by
      apply Subtype.ext
      apply TestFunction.ext
      intro x
      have hset : (K : Set G) = e ⁻¹' (L : Set H) := Set.ext fun y => hKL y
      have hmeas : μ.real (K : Set G) = ν.real (L : Set H) := by
        rw [hset, Measure.real, Measure.real,
          he.measure_preimage L.isOpen.measurableSet.nullMeasurableSet]
      change (ν.real (L : Set H) : ℂ)⁻¹ * (L : Set H).indicator (fun _ => (1 : ℂ)) (e x) =
        (μ.real (K : Set G) : ℂ)⁻¹ * (K : Set G).indicator (fun _ => (1 : ℂ)) x
      rw [hmeas]
      congr 1
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem (show e x ∈ (L : Set H) from (hKL x).mp hx),
          Set.indicator_of_mem (show x ∈ (K : Set G) from hx)]
      · rw [Set.indicator_of_notMem (show e x ∉ (L : Set H) from fun h => hx ((hKL x).mpr h)),
          Set.indicator_of_notMem (show x ∉ (K : Set G) from hx)])
    (by
      intro f g
      apply Subtype.ext
      exact pullback_convolution e μ ν he (toHeckeAlgebra ν L hL f) (toHeckeAlgebra ν L hL g))

@[simp]
theorem pullback_apply (he : MeasurePreserving e μ ν) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    (f : Corner ν L hL) (x : G) :
    pullback e μ ν K hK L hL he hKL f x = f (e x) := rfl

/-- The pullback of Hecke algebras is injective. -/
theorem pullback_injective (he : MeasurePreserving e μ ν)
    (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L) :
    Function.Injective (pullback e μ ν K hK L hL he hKL) := by
  intro f g hfg
  apply Subtype.ext
  apply TestFunction.ext
  intro y
  have h := congrArg (fun a : Corner μ K hK => a (e.symm y)) hfg
  change f (e (e.symm y)) = g (e (e.symm y)) at h
  rwa [e.apply_symm_apply] at h

/-- The pullback of Hecke algebras is surjective. -/
theorem pullback_surjective (he : MeasurePreserving e μ ν)
    (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L) :
    Function.Surjective (pullback e μ ν K hK L hL he hKL) := by
  intro f
  have hLK : ∀ y : H, y ∈ L ↔ e.symm y ∈ K := fun y => by
    rw [hKL, e.apply_symm_apply]
  refine ⟨⟨TestFunction.pullback e.symm.toHomeomorph (toHeckeAlgebra μ K hK f),
    pullback_mem_biInvariant e.symm L K hLK f.property⟩, ?_⟩
  apply Subtype.ext
  apply TestFunction.ext
  intro x
  change f (e.symm (e x)) = f x
  rw [e.symm_apply_apply]

end HeckeAlgebra.Corner

end Langlands.Hecke

namespace Langlands.Character

open HarmonicAnalysis MeasureTheory MeasureTheory.Measure

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [T2Space H] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace H]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The distribution character of the pullback of an admissible representation along a
Haar-measure-preserving isomorphism of topological groups, at the pullback of a test function,
is the distribution character of the representation at the test function. -/
theorem distribution_pullback (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] (he : MeasurePreserving e μ ν)
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ)
    (hρG : IsAdmissible (ρ.comp e.toMonoidHom)) (f : SchwartzBruhat H) :
    distribution μ (ρ.comp e.toMonoidHom) hρG (Hecke.TestFunction.pullback e.toHomeomorph f) =
      distribution ν ρ hρ f := by
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  exact Hecke.integratedAction_pullback e μ ν he ρ hρ.1 hρG.1 f x

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [T2Space H]
  [LocallyCompactSpace H] [TotallyDisconnectedSpace H] in
/-- The test function of the pullback of a Hecke algebra element is the pullback of its test
function. -/
theorem cornerTestFunction_pullback (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] (he : MeasurePreserving e μ ν)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (L : OpenSubgroup H) (hL : IsCompact (L : Set H)) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    (h : Hecke.HeckeAlgebra.Corner ν L hL) :
    cornerTestFunction μ K hK (Hecke.HeckeAlgebra.Corner.pullback e μ ν K hK L hL he hKL h) =
      Hecke.TestFunction.pullback e.toHomeomorph (cornerTestFunction ν L hL h) := rfl

/-- The distribution character of a pulled back representation at the pullback of a Hecke
algebra element. -/
theorem distribution_cornerTestFunction_pullback (e : G ≃ₜ* H) (μ : Measure G) (ν : Measure H)
    [μ.IsHaarMeasure] [ν.IsHaarMeasure] (he : MeasurePreserving e μ ν)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (L : OpenSubgroup H) (hL : IsCompact (L : Set H)) (hKL : ∀ x : G, x ∈ K ↔ e x ∈ L)
    (ρ : Representation ℂ H V) (hρ : IsAdmissible ρ)
    (hρG : IsAdmissible (ρ.comp e.toMonoidHom)) (h : Hecke.HeckeAlgebra.Corner ν L hL) :
    distribution μ (ρ.comp e.toMonoidHom) hρG
        (cornerTestFunction μ K hK (Hecke.HeckeAlgebra.Corner.pullback e μ ν K hK L hL he hKL h)) =
      distribution ν ρ hρ (cornerTestFunction ν L hL h) := by
  rw [cornerTestFunction_pullback]
  exact distribution_pullback e μ ν he ρ hρ hρG _

end Langlands.Character
