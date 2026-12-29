import Langlands.Endoscopy.Real.ProductRealRotationLiftTrace

/-! # The full sign transform of integrated coset traces -/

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

/-- Independent reference lifts for the oriented classes of one section. -/
abbrev RowLifts (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (φ : OrthogonalSection m χ)
    (α : ℤˣ →* MulAut G) := (X : F.OrientedClasses.{u,v,w} μ φ) → UnitaryLift α X.out.val

variable (U : F.RowLifts.{u,v,w} μ φ α) (ρ : RowExtensions.{u,v,w} F μ Y z) (a : ℤˣ)
  (f : TestFunction R 1)

/-- Sum the integrated packet terms on the component opposite the dual component. -/
def traceTransform (U : F.RowLifts.{u,v,w} μ φ α) (ρ : RowExtensions.{u,v,w} F μ Y z)
    (a : ℤˣ) (f : TestFunction R 1) (t : PairSigns m) : ℂ :=
  ∑ᶠ X, liftTerm Y z X (U X) (ρ X) a f t

theorem traceTransform_extended : traceTransform U ρ a f =
    extendedTransform ρ a (fun X => orientedTrace X
      ((U X).twist (extensionEquiv Y z X (ρ X)).component) a⁻¹ f) := rfl

include e B ho in
theorem traceTransform_eq (t : PairSigns m) : traceTransform U ρ a f t =
    alternatingTransform e B ho (fun X => orientedTrace X (U X) a⁻¹ f)
      (supportComponent B ho (toRotationDual m t)) :=
  finsum_congr fun X => liftTerm_eq X (U X) a f Y (ρ X) t e B ho

include e B ho in
theorem traceTransform_independent {Z : FullSigns hn φ C}
    (τ : RowExtensions.{u,v,w} F μ Z z) :
    traceTransform U ρ a f = traceTransform U τ a f := by
  funext t
  rw [traceTransform_eq (e := e) B ho,traceTransform_eq (e := e) B ho]

variable (hs : Function.Bijective (fun X : F.OrientedClasses.{u,v,w} μ φ => supportSigns hn z X))

include e B ho hs in
theorem traceTransform_iff (b : F.OrientedClasses.{u,v,w} μ φ → ℂ) :
    (∀ t, traceTransform U ρ a f t = alternatingTransform e B ho b
      (supportComponent B ho (toRotationDual m t))) ↔
    ∀ X, orientedTrace X (U X) a⁻¹ f = b X := by
  constructor
  · intro ht
    suffices he : (fun X => orientedTrace X (U X) a⁻¹ f) = b from congrFun he
    apply alternatingTransform_injective (e := e) B ho hs
    funext i
    obtain ⟨v,rfl⟩ := (supportComponent B ho).surjective i
    obtain ⟨t,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range v
    exact (traceTransform_eq (e := e) B ho U ρ a f t).symm.trans (ht t)
  · intro hb t
    rw [traceTransform_eq (e := e) B ho,funext hb]

include e B ho hs in
theorem traceTransform_one (t : PairSigns m) : traceTransform U ρ 1 f t =
    ∫ g : R.zeroGroup, f.val (g : G) * weightedCharacter (fun X : F.OrientedClasses.{u,v,w} μ φ =>
      alternatingPairing e B ho X (supportComponent B ho (toRotationDual m t))) g ∂μ := by
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  rw [traceTransform_eq (e := e) B ho,inv_one]
  simp only [alternatingTransform,weightedCharacter,finsum_eq_sum_of_fintype,orientedTrace_one,
    Finset.mul_sum,mul_left_comm (f.val _)]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun X _ => (integral_const_mul _ _).symm
  · exact fun X _ => ((oriented_discreteTerm X).character.2.1 f.val f.property).const_mul _

variable {S : Type r} [MeasurableSpace S] (ν : Measure S) (b : S → F.OrientedClasses.{u,v,w} μ φ → ℂ)
  (hb : ∀ X, Integrable (fun s => b s X) ν)

include e B ho hs hb in
theorem traceTransform_integral_iff :
    (∀ t, traceTransform U ρ a f t = ∫ y, alternatingTransform e B ho (b y)
      (supportComponent B ho (toRotationDual m t)) ∂ν) ↔
    ∀ X, orientedTrace X (U X) a⁻¹ f = ∫ y, b y X ∂ν := by
  let : Fintype (F.OrientedClasses.{u,v,w} μ φ) := Fintype.ofEquiv _ (Equiv.ofBijective _ hs).symm
  have hcomm (i : Ω) : (∫ y, alternatingTransform e B ho (b y) i ∂ν) =
      alternatingTransform e B ho (fun X => ∫ y, b y X ∂ν) i := by
    simp only [alternatingTransform,finsum_eq_sum_of_fintype]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun X _ => integral_const_mul _ _
    · exact fun X _ => (hb X).const_mul _
  simp only [hcomm]
  exact traceTransform_iff (e := e) B ho U ρ a f hs _

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
