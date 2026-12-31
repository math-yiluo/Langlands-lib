import Langlands.Stabilization.Ordinary.Spectral.ProbeLimits
import Langlands.Stabilization.Ordinary.Spectral.CoordinateTrace
import Langlands.Stabilization.Ordinary.Spectral.FullColumns

/-! Character limits on the slices of a full convolution. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6700
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Langlands.Global Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Analysis.OperatorIdeals
open Langlands.Stabilization.Local.WeightedCharacters.SemiGlobal
open scoped CategoryTheory.MonObj Classical CompactlySupported Topology TensorProduct

namespace Langlands.Stabilization.Ordinary.Spectral

open KernelRank CentralDatum.Level LevelTensor LocalHeightProduct
open private countable from Langlands.Stabilization.Ordinary.Spectral.LocalHeightProduct
attribute [local instance] countable Measures.haar secondCountableDomain

namespace SliceLimits

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {A : CentralDatum F G} {L : A.Level}
    (dy : ∀ v, Measure (localKernel L v)) [∀ v, (dy v).IsHaarMeasure] (g : L.Domain)
    (f : C_c(L.Domain, ℂ))
    (σ : ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))
    (v : L.V) (w : ℕ → C(localKernel L v, ℂ))

/-- Only the moments on the specified slices are tested. The uniform bound may
vary with the place, representation, height and full test. -/
def Tests : Prop :=
  let t := restrictSlice (closed_translate L g) f
  (∀ y, Tendsto (fun n => moment dy t v y (w n)) atTop
    (𝓝 (operatorTrace (atPlace g v y dy σ f)))) ∧
  ∃ B : ℝ, ∀ n y, ‖moment dy t v y (w n)‖ ≤ B

variable {m : L.Measures} {Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val)}
    (R : Factors.Realization m Q) (i : Factors.Index Q) (b : C_c(L.Domain, ℂ))
    {I W : Type*} [Fintype I] [Fintype W]
    {M : W → Type*} [∀ w, AddCommGroup (M w)] [∀ w, Module ℂ (M w)]
    (e : W ≃ ↥L.V) (q : ⨂[ℂ] w, M w) (d : I → ℂ) (π : I → L.Unitary.{0})
    (τ : I → ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val))
    (l : ∀ w, ℕ → M w →ₗ[ℂ] ℂ) (u : I → ∀ v, ℕ → C(localKernel L v, ℂ))
    (a : ∀ w, M w →ₗ[ℂ] ℂ)

/-- A comparison at independent probe indices gives a row of full fibre traces. -/
theorem evaluate_eq (p : ∀ r, LevelTensor (π r) (τ r)) (ha : ∀ r, Admissible Q (τ r))
    (h : Matches e q dy (restrictSlice (closed_translate L g)
      (outerProduct m (R.level i).kernel b)) d l u)
    (hl : ∀ w x, Tendsto (fun n => l w n x) atTop (𝓝 (a w x)))
    (hu : ∀ r v, Tests dy g (outerProduct m (R.level i).kernel b) (τ r) v (u r v)) :
    evaluate a q = ∑ r, d r * fibreTrace L dy (π r) (outerProduct m (R.level i).kernel b) g := by
  have : ∀ v, LocallyCompactSpace (localKernel L v) := fun v => (closed_local L v).locallyCompactSpace
  have : ∀ v, SigmaFinite (dy v) := fun v => by infer_instance
  let z (r : I) (v : L.V) := (factor (τ r) R (ha r) i v).comp (argument g v)
  have hz (r : I) (v : L.V) : Approaches dy (restrictSlice (closed_translate L g)
      (outerProduct m (R.level i).kernel b)) v (u r v) (z r v) := by
    refine ⟨fun y => ?_, (hu r v).2⟩
    have hy := (hu r v).1 y
    rw [(atPlace_trace g v y R dy (τ r) (ha r) i b).2] at hy
    exact hy
  refine (compare e q dy _ d l u a z h hl hz).trans (Finset.sum_congr rfl ?_)
  intro r _
  exact congrArg (d r * ·) (fibre_factor (p r) dy R (ha r) i b g).symm

/-- The two approximations refer to the same test and allow independent
indices at different places. -/
def Probed : Prop :=
  ∃ (l : ∀ w, ℕ → M w →ₗ[ℂ] ℂ) (u : I → ∀ v, ℕ → C(localKernel L v, ℂ)),
    Matches e q dy (restrictSlice (closed_translate L g) f) d l u ∧
    (∀ w x, Tendsto (fun n => l w n x) atTop (𝓝 (a w x))) ∧
    (∀ r v, Tests dy g f (τ r) v (u r v))

/-- Realizations for precisely the entries of a finitely supported row. -/
structure RowModels (Q : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))
    (d : L.Unitary.{0} →₀ ℂ) where
  localRep : ↥d.support → ∀ v : L.V, UnitaryClass.{0,0} (PlaceGroupPoints F G v.val)
  tensor : ∀ r : ↥d.support, LevelTensor r.val (localRep r)
  admissible : ∀ r, Admissible Q (localRep r)

variable {c : L.Unitary.{0} →₀ ℂ} (T : RowModels (L := L) Q c)

def RowModels.compares : Prop :=
  Probed dy g f e q (fun r : ↥c.support => c r.val) T.localRep a

theorem RowModels.row (h : T.compares dy g (outerProduct m (R.level i).kernel b) e q a) :
    evaluate a q = ∑ r ∈ c.support, c r * fibreTrace L dy r (outerProduct m (R.level i).kernel b) g := by
  obtain ⟨l,u,he,hl,hu⟩ := h
  rw [← Finset.sum_attach c.support]
  exact evaluate_eq dy g R i b e q (fun r : ↥c.support => c r.val) Subtype.val T.localRep l u a
    T.tensor T.admissible he hl hu

end SliceLimits

namespace FibreInversion.HeightCuts

open SliceLimits
attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  Slicing.finite

universe l

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} {D : L.CharacterData.{0,l}} {M : S.Levi} {P : FibreInversion D M}
    {j : P.Choices} {Q : ∀ v : (L.atLevi M).V, Factors (PlaceGroupPoints F (B.group M).G v.val)}
    (R : Factors.Realization (D.measures M) Q)

local notation "J" => L.atLevi M

variable (dy : ∀ v, Measure (localKernel (L.atLevi M) v)) [∀ v, (dy v).IsHaarMeasure]
    (s : Base (L.atLevi M) → (L.atLevi M).Domain)
    [MeasurableSpace (Base (L.atLevi M))] {base : Measure (Base (L.atLevi M))}
    (C : P.HeightCuts j base)

def columnForms (a : P.Labels) (b : P.Cuts j) (w : (P.branch j).Q.ι) :
    P.LocalClass j w →ₗ[ℂ] ℂ :=
  LinearMap.comp ((P.place (P.loc j w)).trace (a (P.loc j w))) (b w)

/-- Local models are fixed on the support of a row. The probes themselves may
depend on the height and the two level indices. -/
def TestedColumn (a : P.Labels) (d : L.Rep.{0} M →₀ ℂ) : Prop :=
  ∃ T : RowModels (L := J) Q d,
    ∀ (i : Factors.OuterIndex Q) (k : Factors.Index Q),
      let K := R.level (Factors.forget i)
      let b := LevelKernel.middle R.level k
      let f := outerProduct (D.measures M) K.kernel b
      ∀ᵐ x ∂base, T.compares (M := P.LocalClass j) dy (s x) f
        (P.loc j) (P.inducingTensor j (K.test b)) (columnForms (P := P) (j := j) a (C.cut x))

theorem full_of_tested (a : P.Labels) (d : L.Rep M →₀ ℂ) (h : C.TestedColumn R dy s a d) :
    C.FullColumn R dy s a d := by
  obtain ⟨T,ht⟩ := h
  intro i k
  filter_upwards [ht i k] with x hx
  exact T.row (M := P.LocalClass j) dy (s x) R (Factors.forget i) (LevelKernel.middle R.level k)
    (P.loc j) _ (columnForms (P := P) (j := j) a (C.cut x)) hx

variable {E : NumberField.InfinitePlace F → Type} [∀ w, Ring (E w)]
    [∀ w, Algebra ℝ (E w)] [∀ w, FiniteDimensional ℝ (E w)] [∀ w, TopologicalSpace (E w)]
    [∀ w, IsModuleTopology ℝ (E w)]

theorem identify_tested [BorelSpace (Base J)] (T : LevelModel (E := E) J)
    (hs : Measurable s) (hr : Function.RightInverse s (label J))
    (A : P.HeightCuts j (slicing J dy (D.measures M) (levi_reductive B M)).base)
    (hz : ∀ v, (P.place v).Supported (j v)) (d : P.Labels → L.Rep M →₀ ℂ)
    (h : ∀ a, P.productEntry j a ≠ 0 → A.TestedColumn
      (T.realization (D.measures M) (B.group M).smooth (levi_reductive B M)) dy s a (d a)) :
    (P.branch j).T.delta = P.assemble d j :=
  A.identify_full dy s T hs hr hz d fun a ha => A.full_of_tested _ dy s a (d a) (h a ha)

end FibreInversion.HeightCuts

end Langlands.Stabilization.Ordinary.Spectral

#check Langlands.Stabilization.Ordinary.Spectral.FibreInversion.HeightCuts.TestedColumn
