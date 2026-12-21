import Langlands.Endoscopy.Real.ProductRealChamberSeed
import Langlands.Endoscopy.Real.ProductRealReflect
import Langlands.Endoscopy.Parameter.DirectSumLProof

/-! # Central action of the signed discrete series family -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization

open MeasureTheory RealReductive RealReductive.RealReductiveGroup Parameter NumberField CM
open scoped RealReductive

universe u v w uG uV uA
variable {A : Type uA} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type uG} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {D : RealData.{w} s} {x : RealSum} {k : s.I → ℕ}

section Scalar
/-- Standard image with scalar tests on the classical factor. -/
def scalarData (s : Shape) {Z : Type w} [CommGroup Z] (a : Z →* ℂˣ) : RealData s where
  Z := Z
  inImage := StandardImage s (realMark s.eta)
  centre := scalarCentre s a

variable {Z : Type w} [CommGroup Z] (a : Z →* ℂˣ) (ha : a ^ 2 = 1)

theorem scalarData_accepts : (scalarData s a).AcceptsStandard := fun _ _ _ _ h => h

theorem Discrete.toScalarData (hx : Discrete D x k) : Discrete (scalarData s a) x k := by
  refine ⟨hx.series, ?_, hx.generic, hx.degree_eq, hx.distinct, hx.weights, hx.realization⟩
  rw [(weightModel_iff _ _ _).mp hx.weightModel]
  exact standardImage_realSum directSumL hx.weights

end Scalar

namespace Cartan.Frame
variable (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- Discrete occurrences on the classical factor with the signed weights
read from the Weil blocks. Membership does not use the proposed central character. -/
def Family (x : RealSum) (π : HilbertRepresentation.{uG,uV} G) : Prop :=
  ∃ l : s.I → ℕ, WeightModel s l x ∧ (∀ i, (s.kind i).Weight (l i)) ∧
    ∃ (C : Chamber s l) (flip : Orthogonal s → Bool),
      DiscreteOccurrence R 𝔥 P (F.lift l C.place flip) μ 1 π

variable (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) (hind : LinearIndependent ℝ F.form)

set_option maxHeartbeats 600000 in
include hc ht hP hind in
theorem family_nonempty (hx : Discrete D x k) :
    ∃ π : HilbertRepresentation.{uG,uV} G, F.Family μ x π := by
  have hF := F.standardCoroots (connectedRealPointsInnerType A G R hc) ht hP hind
  obtain ⟨π,ho⟩ := Frame.realize.{uA,uG,uV} hc ht hP F hF hx.chamber (fun _ => false) μ
  exact ⟨π,k,hx.weightModel,hx.weights,hx.chamber,fun _ => false,ho⟩

variable {F μ} {π : HilbertRepresentation.{uG,uV} G}

omit [μ.IsHaarMeasure] in
theorem Family.series (h : F.Family μ x π) : R.IsDiscreteSeriesModuloSplit μ 1 π := by
  obtain ⟨_,_,_,_,_,ho⟩ := h
  exact ho.series

variable {Z : Type w} [CommGroup Z] (a : Z →* ℂˣ) (ha : a ^ 2 = 1)
  (z : Z →* R.cartanCentralSubgroup 𝔥) (hz : ∀ t j, F.coord j (z t).val = a t)

include hc ht hP ha hz in
/-- The action is uniform across all choices, even if the same standard
class has multiple row presentations. -/
theorem Family.action (h : F.Family μ x π) (hx : Discrete D x k) (t : Z) (v₀ : π.Space) :
    π.action (((z t).val : R.zeroGroup) : G) v₀ = (scalarCentre s a x t : ℂ) • v₀ := by
  obtain ⟨l,hw,hl,C,flip,ho⟩ := h
  have hy : Discrete D x l := {hx with weights := hl, realization := hw}
  rw [ho.action hc ht.isThetaStableCartan hP]
  exact congrArg (fun b : ℂˣ => (b : ℂ) • v₀) (
    F.central l C.place flip hc (hy.toScalarData a) a ha t _ (hz t))

include hc ht hP ha hz in
theorem Family.character_iff (h : F.Family μ x π) (hx : Discrete D x k) (χ : Z →* ℂˣ) :
    χ = scalarCentre s a x ↔ ∀ t : Z, ∃ v₀ : π.Space, v₀ ≠ 0 ∧
      π.action (((z t).val : R.zeroGroup) : G) v₀ = (χ t : ℂ) • v₀ := by
  constructor
  · rintro rfl t
    let _ : Nontrivial π.Space := h.series.1.1
    obtain ⟨v₀,hv⟩ := exists_ne (0 : π.Space)
    exact ⟨v₀,hv,h.action hc ht hP a ha z hz hx t v₀⟩
  · intro hχ
    refine MonoidHom.ext fun t => Units.ext ?_
    obtain ⟨v₀,hv,he⟩ := hχ t
    exact smul_left_injective ℂ hv (he.symm.trans (h.action hc ht hP a ha z hz hx t v₀))

end Cartan.Frame

variable {Z : Type w} [CommGroup Z] (a : Z →* ℂˣ) (ha : a ^ 2 = 1)

/-- In these data the two fields have common scales without any additional
condition on central eigenvalues. -/
theorem Discrete.common_scalarData (hx : Discrete (scalarData s a) x k) (B : ℕ) :
    let Q := (scalarChart (scalarData s a) a ha).problem B s.scalarResidues hx directSumL
      (scalarData_accepts a) 1
    ∀ {K : Type u} [Field K] [NumberField K] {L : Type v} [Field L] [NumberField L]
      (T : CentralTests s K) (U : CentralTests s L) (u₀ : InfinitePlace K) (t : InfinitePlace L),
      CommonScales Q u₀ (T.corrected Q u₀ 1) t (U.corrected Q t 1) :=
  hx.scalar_common a ha B directSumL (scalarData_accepts a) (fun _ _ _ => rfl)

end Langlands.Endoscopy.Real.ProductGlobalization
