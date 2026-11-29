import Langlands.BaseChange.SplitPlaceAuxiliaryTests
import Langlands.TraceFormula.CyclicTraceLocalHaar

/-!
# The normalized local Haar measures at a split place form a split product

`SplitPlaceNormalizedHaarStatement`: in completion coordinates `Θ : K_p ⊗_K L ≃ K_p^l` at a
finite place `p`, the product-normalized Haar measure `TraceFormula.finiteWeilProductHaar` of
`GL_n(K_p ⊗_K L)`, pushed forward by `Θ`, is a split product Haar measure
(`IsSplitProductHaar`) for the Haar measure `TraceFormula.finiteIntegralHaar` of `GL_n(K_p)`
giving `GL_n` of the integers mass one. `splitPlaceNormalizedHaar` proves it. See the paired
Markdown.
-/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Global Global.AdelicFunctoriality IsDedekindDomain
open scoped NumberField FiniteExtension TensorProduct

/-- **The normalized Haar measures at a split place.** Let `L/K` be a finite extension of
number fields in one universe, `p` a finite place of `K`, `ι : Fin l ≃ FinitePlacesAbove L p`
an enumeration of the places above `p` and `Θ : K_p ⊗_K L ≃ K_p^l` an isomorphism of
`K_p`-algebras whose `i`-th coordinate is the `ι i`-component of `finiteTensorMap p` read
through the completed inclusion `K_p → L_{ι i}`. Give `K_p ⊗_K L` its module topology over
`K_p` and the groups `GL_n(K_p)`, `GL_n(K_p ⊗_K L)`, `GL_n(K_p^l)` their Borel σ-algebras.
Then the measure `μE = TraceFormula.finiteWeilProductHaar K L n p` on `GL_n(K_p ⊗_K L)` is a
Haar measure and its pushforward by `Θ` is a split product Haar measure for
`TraceFormula.finiteIntegralHaar K n p`. The measure enters as a variable `μE` with the
hypothesis `μE = TraceFormula.finiteWeilProductHaar K L n p`, so that it is a measure for the
Borel σ-algebra of the module topology on `K_p ⊗_K L` named in the statement. -/
def SplitPlaceNormalizedHaarStatement : Prop :=
  ∀ (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (p : Langlands.Global.FinitePlace K) (n l : ℕ)
    (ι : Fin l ≃ FinitePlacesAbove L p)
    (Θ : p.adicCompletion K ⊗[K] L ≃ₐ[p.adicCompletion K] (Fin l → p.adicCompletion K)),
    (∀ y i, finiteTensorMap p y (ι i) =
      algebraMap (p.adicCompletion K) ((ι i).1.adicCompletion L) (Θ y i)) →
    letI : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
      moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
    letI : MeasurableSpace (GeneralLinear n (p.adicCompletion K)) := borel _
    letI : MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L)) := borel _
    letI : MeasurableSpace (GeneralLinear n (Fin l → p.adicCompletion K)) := borel _
    ∀ μE : Measure (GeneralLinear n (p.adicCompletion K ⊗[K] L)),
      μE = TraceFormula.finiteWeilProductHaar K L n p →
      μE.IsHaarMeasure ∧
        IsSplitProductHaar (TraceFormula.finiteIntegralHaar K n p)
          (Measure.map (Matrix.GeneralLinearGroup.map Θ.toRingHom) μE)

/-- Proof of `SplitPlaceNormalizedHaarStatement`: `TraceFormula.finiteWeilProductHaar_map`
identifies the image of the upper measure under the completion chart with the product of the
normalized measures, and `isSplitProductHaar_normalizedCompactOpenHaar` concludes. -/
theorem splitPlaceNormalizedHaar : SplitPlaceNormalizedHaarStatement.{u} := by
  intro K L _ _ _ _ _ _ p n l ι Θ hι
  let _ : TopologicalSpace (p.adicCompletion K ⊗[K] L) :=
    moduleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
  have : IsModuleTopology (p.adicCompletion K) (p.adicCompletion K ⊗[K] L) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n (p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear n (p.adicCompletion K)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L)) := borel _
  have : BorelSpace (GeneralLinear n (p.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear n (Fin l → p.adicCompletion K)) := borel _
  have : BorelSpace (GeneralLinear n (Fin l → p.adicCompletion K)) := ⟨rfl⟩
  let _ : ∀ w : FinitePlacesAbove L p,
      MeasurableSpace (GeneralLinear n (w.1.adicCompletion L)) := fun _ => borel _
  have : ∀ w : FinitePlacesAbove L p, BorelSpace (GeneralLinear n (w.1.adicCompletion L)) :=
    fun _ => ⟨rfl⟩
  have hc : (TraceFormula.finiteTensorGLCoordinates K L p n :
      GeneralLinear n (p.adicCompletion K ⊗[K] L) →
        ∀ q : FinitePlacesAbove L p, GeneralLinear n (q.1.adicCompletion L)) =
      fun g w => Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) g :=
    funext fun g => funext fun w => TraceFormula.finiteWeilMatrixCoordinates_apply K L n p g w
  intro μE hμE
  have hmap : Measure.map (fun g (w : FinitePlacesAbove L p) => Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove L p => q.1.adicCompletion L) w).comp
          (finiteTensorMap p).toRingHom) g) μE =
      Measure.pi fun w : FinitePlacesAbove L p =>
        RankinSelberg.normalizedCompactOpenHaar (FiniteAdelicGL.localIntegral L n w.1)
          (FiniteAdelicGL.isCompact_localIntegral L n w.1) := by
    rw [hμE]
    exact (congrArg (fun f : GeneralLinear n (p.adicCompletion K ⊗[K] L) →
        ∀ q : FinitePlacesAbove L p, GeneralLinear n (q.1.adicCompletion L) =>
      Measure.map f (TraceFormula.finiteWeilProductHaar K L n p)) hc).symm.trans
      (TraceFormula.finiteWeilProductHaar_map K L n p)
  refine ⟨?_, isSplitProductHaar_normalizedCompactOpenHaar p Θ ι hι μE hmap⟩
  rw [hμE]
  exact TraceFormula.finiteWeilProductHaar_isHaar K L n p

end Langlands.BaseChange
