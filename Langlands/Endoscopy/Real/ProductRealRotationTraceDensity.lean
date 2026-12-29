import Langlands.Endoscopy.Real.ProductRealRotationTraceTransform

/-! # Integrated comparisons on the elliptic locus -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open SemidirectProduct RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open CM Parameter Weil.Archimedean
attribute [local instance] RotationDatum.galoisAction

universe u v w r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  {α : ℤˣ →* MulAut G} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {z : PairSigns m} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {Y : FullSigns hn φ C} {n : ℕ} {d : ℝˣ} {e : Chart d z} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))
variable (U : F.RowLifts.{u,v,w} μ φ α) (ρ : RowExtensions.{u,v,w} F μ Y z) (a : ℤˣ)
  (f : TestFunction R 1)
  (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))
  {S : Type r} [MeasurableSpace S] (ν : Measure S)
  (b : S → F.OrientedClasses.{u,v,w} μ φ → ℂ)

/-- A density represents a scalar by an absolutely convergent integral. -/
def TraceIntegral (ν : Measure S) (D : S → ℂ) (z : ℂ) : Prop :=
  Integrable D ν ∧ z = ∫ y, D y ∂ν

include e B ho hs in
theorem alternatingTransform_integrable_iff :
    (∀ t, Integrable (fun y => alternatingTransform e B ho (b y)
      (supportComponent B ho (toRotationDual m t))) ν) ↔
    ∀ X, Integrable (fun y => b y X) ν := by
  classical
  constructor
  · intro h X
    have h' (i : Ω) : Integrable (fun y => alternatingTransform e B ho (b y) i) ν := by
      obtain ⟨v,rfl⟩ := (supportComponent B ho).surjective i
      obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range v
      exact h t
    let : Fintype Ω := Fintype.ofEquiv _ (supportComponent B ho)
    simp_rw [← alternatingTransform_inversion (e := e) B ho hs (b _) X,
      finsum_eq_sum_of_fintype,div_eq_mul_inv]
    exact (integrable_finsetSum _ (fun i _ => (h' i).const_mul _)).mul_const _
  · intro h t
    let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
    simp only [alternatingTransform,finsum_eq_sum_of_fintype]
    exact integrable_finsetSum _ (fun X _ => (h X).const_mul _)

include e B ho hs in
theorem traceTransform_density_iff (V : S → PairSigns m → ℂ)
    (hV : ∀ t, ∀ᵐ y ∂ν, V y t = alternatingTransform e B ho (b y)
      (supportComponent B ho (toRotationDual m t))) :
    (∀ t, TraceIntegral ν (fun y => V y t) (traceTransform U ρ a f t)) ↔
    ∀ X, TraceIntegral ν (fun y => b y X) (orientedTrace X (U X) a⁻¹ f) := by
  unfold TraceIntegral
  rw [forall_and,forall_and]
  have hInt := alternatingTransform_integrable_iff (e := e) B ho hs ν b
  have hI : (∀ t, Integrable (fun y => V y t) ν) ↔ ∀ X, Integrable (fun y => b y X) ν :=
    (forall_congr' fun t => integrable_congr (hV t)).trans hInt
  rw [hI]
  refine and_congr_right fun hb => ?_
  rw [← traceTransform_integral_iff (e := e) B ho U ρ a f hs ν b hb]
  exact forall_congr' fun t => by rw [integral_congr_ae (hV t)]

open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin

variable [NeZero m] {E : ComplexChart e} {j : Chart d (alternating m)} {J : ComplexChart j}
  {L : Module.Dual ℂ (algebra m)} (hL : C.StableSource hn E J L)
  (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
  (weight : S → ℂ) (t : S → PairSigns m) (δ : S → EvenOrthogonal.full m d)
  (p : S → CompactElliptic m) (V : S → PairSigns m → ℂ)

include B ho hs hL in
theorem traceTransform_factored_iff
    (hreg : ∀ᵐ y ∂ν, weight y ≠ 0 →
      (∃ (i : Chart d (t y)) (I : ComplexChart i), I.Realizes (δ y) (p y)) ∧
      Function.Injective (eigenvalues (includeCircle m (p y))) ∧
      C.FactoredComparison hn E J L η (t y) (δ y) (p y) (V y)) :
    (∀ r, TraceIntegral ν (fun y => weight y * V y r) (traceTransform U ρ (-1) f r)) ↔
    ∀ X, TraceIntegral ν (fun y => weight y * twistedValue hn z (t y) (C.shiftedWeight hn) (p y) X)
      (orientedTrace X (U X) (-1) f) := by
  let b' (y : S) (X : F.OrientedClasses.{u,v,w} μ φ) :=
    weight y * twistedValue hn z (t y) (C.shiftedWeight hn) (p y) X
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  have hV (r : PairSigns m) : ∀ᵐ y ∂ν, weight y * V y r = alternatingTransform e B ho (b' y)
      (supportComponent B ho (toRotationDual m r)) := by
    filter_upwards [hreg] with y hy
    by_cases hzero : weight y = 0
    · simp [alternatingTransform,b',hzero]
    obtain ⟨⟨i,I,hδ⟩,hu,hv⟩ := hy hzero
    obtain ⟨c⟩ := EllipticSum.exists_section realEllipticWeylSum r
    have hb : C.shiftedWeight hn none = 0 := by
      rw [hL.shiftedWeight_eq]
      rfl
    have he := twistedComparison_twistedValue (e := e) B ho hs I hb hδ hu r c
    rw [(hL.factoredComparison_iff η hδ hu _).mp hv r c,← he]
    simp only [alternatingTransform,b',finsum_eq_sum_of_fintype,Finset.mul_sum,
      mul_left_comm (weight y)]
  simpa only [inv_neg,inv_one] using traceTransform_density_iff (e := e) B ho U ρ (-1) f hs ν b'
    (fun y r => weight y * V y r) hV

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
