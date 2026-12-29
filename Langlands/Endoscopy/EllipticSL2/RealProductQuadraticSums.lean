import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticCentral
import Langlands.Endoscopy.EllipticSL2.RealProductFiniteTransfer
import Langlands.Endoscopy.TransferFactor.ArchCentralFiniteSums

/-! # Finite combinations of quadratic transfers with corrected orbital values -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
set_option autoImplicit false
attribute [local instance] quadraticNumberField
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

variable {K : Type} [Field K] [NumberField K] {I J H : Type*}
  (r : I ↪ RealPlace K) {d : K} [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (θ : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ)
  (hs : ∀ i, θ i (torusMinusOne _) = -1)

/-- A pure real product and one finite test. -/
abbrev PureSource (I : Type*) (S : Finset (FinitePlace K)) :=
  (I → groupTests) × SchwartzBruhat (Coordinates S)

/-- Source and auxiliary presentations share the same finite test space. -/
abbrev QuadraticTest (S : Finset (FinitePlace K)) :=
  ((I → groupTests) ⊕ (∀ i, realAuxiliaryTests (polarFamily r d θ i))) ×
    SchwartzBruhat (Coordinates S)

variable [Fintype I] [DecidableEq I] [Fintype J] [Fintype H]
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0)
  (A : Measures hz) (p : J → (I → Bool) → LocalRow d W →₀ ℂ)
  (c : H → LocalRow d W →₀ ℂ)
  (a t : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (radicands r d i) (u i))
  (ξ : HeckeCharacter (Extension d))
  (X : globalSamples r S d W → (Extension d)ˣ) (x : H → (Extension d)ˣ) (s : I → ℝˣ)

/-- Regular rows with finite correction on the chosen principal samples. -/
def quadraticRows : QuadraticTest r θ S → Row d W → ℂ :=
  auxiliaryRows r (scaledSample fun v => finiteCorrection ξ (X (index r v)))
    a t ν (principalPairs r ∘ X) (polarFamily_smooth r d θ) (polarFamily r d θ)
      (fun i => (θ i).toMonoidHom) s

/-- The source orbital sum and the target masses corrected on their own lifts. -/
def quadraticValues : QuadraticTest r θ S → ℂ :=
  finiteAuxiliaryValues r hz A p (fun k => (finiteCorrection ξ (x k) : ℂ) • c k)
    (principalPairs r ∘ x) (polarFamily_smooth r d θ)

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  (hu : ∀ i, u i ∉ normSubgroup (radicands r d i))
  (hν : ∀ i l h, CompatibleOrbits (μ i) (dt i) (ν i l h))
  (hX : ∀ v, atReal r (hilbertMap d (X v)) = v.val)

/-- Include a finite combination into the source presentation. -/
def sourceSum (l : PureSource I S →₀ ℂ) : QuadraticTest r θ S →₀ ℂ :=
  l.mapDomain fun b => (.inl b.1, b.2)

/-- Transfer first, then combine coefficients of equal images. -/
def transferSum (l : PureSource I S →₀ ℂ) : QuadraticTest r θ S →₀ ℂ :=
  l.mapDomain fun b => (.inr (classicalTransfer r μ dt a t (polarFamily_smooth r d θ) b.1), b.2)

omit [DecidableEq I] in
include hs hu hν hX in
theorem quadratic_aligned {Z : Type*} [Group Z] (L : Z → PureSource I S →₀ ℂ) :
    AlignedSums (quadraticRows r θ a t ν ξ X s) 1
      (sourceSum r θ ∘ L) (transferSum r θ a t μ dt ∘ L) := by
  intro b
  simp only [Function.comp_apply, transferSum, sourceSum, Finsupp.linearCombination_mapDomain,
    MonoidHom.one_apply, Units.val_one, one_smul]
  refine congrArg (fun E => Finsupp.linearCombination ℂ E (L b)) (funext fun y => ?_)
  exact (classicalTransfer_rows r μ dt a t ν hu hν (principalPairs r ∘ X)
    (fun v => (principalPairs_project r _).trans (hX v))
    (polarFamily_smooth r d θ) (polarFamily r d θ) (fun i => (θ i).toMonoidHom) s
    (polarFamily_isChi r d θ hs) (polarFamily_parameter r d θ)
    (fun v => finiteCorrection ξ (X (index r v))) y.1 y.2).symm

variable [Nonempty I] (hW : IsOpen W)

include hs hu hν hX hW in
theorem quadratic_sums_iff :
    (∀ l : PureSource I S →₀ ℂ,
      Finsupp.linearCombination ℂ (quadraticValues r θ hz A p c ξ x) (transferSum r θ a t μ dt l) =
      Finsupp.linearCombination ℂ (quadraticValues r θ hz A p c ξ x) (sourceSum r θ l)) ↔
    FiniteOrbitInterpolation r θ hz A p c a t ν ξ X x s := by
  constructor
  · intro h
    apply (finiteAuxiliary_graph_iff r μ dt a t ν hu hν (principalPairs r ∘ X)
      (fun v => (principalPairs_project r _).trans (hX v))
      (polarFamily_smooth r d θ) (polarFamily r d θ) (fun i => (θ i).toMonoidHom) s
      (polarFamily_isChi r d θ hs) (polarFamily_parameter r d θ)
      (fun v => finiteCorrection ξ (X (index r v))) hW hz A p
      (fun k => (finiteCorrection ξ (x k) : ℂ) • c k) (principalPairs r ∘ x)).mp
    intro f y
    simpa only [transferSum, sourceSum, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_single, one_smul, Function.comp_apply, quadraticValues] using
        (h (Finsupp.single (f, y) 1)).symm
  · intro h l
    have he := quadratic_aligned r θ hs a t ν ξ X s μ dt hu hν hX (fun _ : Unit => l)
    simpa only [Function.comp_apply, MonoidHom.one_apply, Units.val_one, one_mul] using
      he.values (d := quadraticValues r θ hz A p c ξ x) h ()

variable (π : H → J)

/-- Simultaneous equality on finite sums, without any choice of regular sample lifts. -/
def UniformQuadraticSums (q : J → (I → Bool) → LocalRow d W →₀ ℂ) : Prop :=
  ∀ (θ' : ∀ i, Torus (radicands r d i) →ₜ* ℂˣ), (∀ i, θ' i (torusMinusOne _) = -1) →
  ∀ (T : Finset (FinitePlace K)) (V : Set (Coordinates T)) (w : FinitePoints d T),
    V ∈ 𝓝 (localCoords w) →
  ∀ ξ' : HeckeCharacter (Extension d), FiniteNormalization r V θ' ξ' →
  ∀ x' : H → (Extension d)ˣ, (∀ k, atReal r (hilbertMap d (x' k)) = z (π k)) →
  ∀ l : PureSource I S →₀ ℂ,
    Finsupp.linearCombination ℂ (quadraticValues r θ' hz A q c ξ' x')
      (transferSum r θ' a t μ dt l) =
    Finsupp.linearCombination ℂ (quadraticValues r θ' hz A q c ξ' x') (sourceSum r θ' l)

include hW hu hν in
theorem uniformQuadraticSums_iff :
    UniformQuadraticSums r hz A c a t μ dt π p ↔
      UniformFiniteOrbitInterpolation r hz π A c a t ν p := by
  constructor
  · intro h θ' hs' T V w hV ξ' hξ' X' x' s' hX' hx'
    exact (quadratic_sums_iff r θ' hs' hz A p c a t ν ξ' X' x' s' μ dt hu hν hX' hW).mp
      (h θ' hs' T V w hV ξ' hξ' x' hx')
  · intro h θ' hs' T V w hV ξ' hξ' x' hx'
    have hY (v : globalSamples r S d W) : atReal r (hilbertMap d (sampleUnit r v)) = v.val :=
      (exists_sample_unit r v).choose_spec
    exact (quadratic_sums_iff r θ' hs' hz A p c a t ν ξ' (sampleUnit r) x' 1 μ dt hu hν
      hY hW).mpr (h θ' hs' T V w hV ξ' hξ' (sampleUnit r) x' 1 hY hx')

variable [NumberField.IsTotallyReal K] [DecidableEq J]
  (hr : Function.Surjective r) (hinj : Function.Injective z)

include hs hW hu hν hr hinj in
theorem quadratic_sums_measured_iff {T : Finset (FinitePlace K)} {V : Set (Coordinates T)}
    (w : FinitePoints d T) (hV : V ∈ 𝓝 (localCoords w)) (hξ : FiniteNormalization r V θ ξ)
    (hx : ∀ k, atReal r (hilbertMap d (x k)) = z (π k)) :
    (∀ l : PureSource I S →₀ ℂ,
      Finsupp.linearCombination ℂ (quadraticValues r θ hz A p c ξ x) (transferSum r θ a t μ dt l) =
      Finsupp.linearCombination ℂ (quadraticValues r θ hz A p c ξ x) (sourceSum r θ l)) ↔
    ∀ v, (fun j e => p j e v) = weights hz A (factors μ dt (realLambda ∘ a) t)
      (collect π fun k => c k v) := by
  have hY (v : globalSamples r S d W) : atReal r (hilbertMap d (sampleUnit r v)) = v.val :=
    (exists_sample_unit r v).choose_spec
  exact (quadratic_sums_iff r θ hs hz A p c a t ν ξ (sampleUnit r) x 1 μ dt hu hν hY hW).trans
    (finiteOrbitInterpolation_measured_iff r θ hs w hV hr hz A p c a t ν π hW hinj μ dt hu hν
      ξ hξ (sampleUnit r) x 1 hY hx)

include hW hu hν hr hinj in
theorem existsUnique_uniformQuadraticSums_iff :
    (∃! q, UniformQuadraticSums r hz A c a t μ dt π q) ↔
      (∀ k, DiagonalCentral (z (π k))) ∨ IsEmpty (LocalRow d W) :=
  (existsUnique_congr fun q =>
    uniformQuadraticSums_iff r hz A q c a t ν μ dt hu hν hW π).trans
      (existsUnique_uniformFiniteOrbitInterpolation_iff r hz π A c a t ν hr hW hinj μ dt hu hν)

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
