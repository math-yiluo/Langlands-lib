import Langlands.Endoscopy.Real.ProductRealRotationTraceMeasurable

/-! # The intrinsic transform of elliptic entries -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating alternating_signature)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
open EvenOrthogonal (Half full)
attribute [local instance] RotationDatum.galoisAction

variable {m : ℕ} {d : ℝˣ} {b : Half m → ℕ} {δ : full m d}

/-- The elliptic contribution for every dual sign, extended by zero on the rest of
the full group. It uses the alternating assignment as origin. -/
def regularTransform (b : Half m → ℕ) (δ : full m d) (r : PairSigns m) : ℂ :=
  rotationTransform (fun y : RotationSigns (alternating m) => regularEntry b y.val δ)
    (toRotationDual m r)

theorem regularTransform_conjugate (hb : b none = 0) (g : full m d) :
    regularTransform b (g * δ * g⁻¹) = regularTransform b δ := by
  funext r
  simp only [regularTransform,regularEntry_conjugate hb]

theorem regularTransform_eq_zero (h : ¬ ∃ a, RegularCoordinates δ a) :
    regularTransform b δ = 0 := by
  funext r
  simp [regularTransform,rotationTransform,regularEntry,h]

variable {s : Shape} {z : PairSigns m} {hn : s.NO = 2 * (m + 1)}
  {k : s.I → ℕ} {C : Chamber s k} {e : Chart d z}

section Factored
variable [NeZero m] {E : ComplexChart e} {j : Chart d (alternating m)} {J : ComplexChart j}
  {L : Module.Dual ℂ (algebra m)} {t : PairSigns m} {i : Chart d t} {I : ComplexChart i}
  {u : CompactElliptic m}

/-- For every choice of auxiliary characters, the factored comparison
at a realized regular point picks out precisely the intrinsic transform. -/
theorem Chamber.StableSource.factoredComparison_iff_regularTransform
    (hL : C.StableSource hn E J L)
    (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
    (hδ : I.Realizes δ u) (hu : u ∈ simpleCoordinates m) (V : PairSigns m → ℂ) :
    C.FactoredComparison hn E J L η t δ u V ↔ V = regularTransform (C.shiftedWeight hn) δ := by
  have hb : C.shiftedWeight hn none = 0 := by rw [hL.shiftedWeight_eq]; rfl
  have hu' : RegularCoordinates δ (t,u) := ⟨⟨i,I,hδ⟩,hu⟩
  have he (r : PairSigns m) (c : EllipticSum.Section r) :
      regularTransform (C.shiftedWeight hn) δ r = EllipticSliced.relatedSum c
        (EllipticCross.blockFactor (alternating m) t r u) (C.shiftedWeight hn) u := by
    obtain ⟨g,x,hx⟩ := EllipticSum.representatives I realEllipticWeyl hδ
    obtain ⟨c'⟩ := EllipticSum.exists_section realEllipticWeylSum t
    have hcoord := fun v i => EllipticSum.conjugate_coordinates I hδ (hx v).1 (hx v).2 i
    simp only [regularTransform,regularEntry_eq hb _ hu']
    exact (twistedEntry_transform (chart_signature j i) r hb c' x hcoord).trans
      (EllipticSliced.compare_sums realEllipticWeylSum realEllipticConnected realEllipticCross
        c' c (alternating m) (C.shiftedWeight hn) hb hu x hcoord)
  rw [hL.factoredComparison_iff η hδ hu]
  constructor
  · intro h
    funext r
    obtain ⟨c⟩ := EllipticSum.exists_section realEllipticWeylSum r
    exact (h r c).trans (he r c).symm
  · rintro rfl
    exact he

end Factored

namespace Frame
universe p v w
variable {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {n : ℕ}
  (B : OrthogonalBlocks φ.toFull (Fin n)) (ho : Nonempty (OrderedPresentation hn φ))
  {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  (hs : Function.Bijective (fun X : F.OrientedClasses.{p,v,w} μ φ => supportSigns hn z X))

include hs in
theorem regularTransform_eq_alternating (r : PairSigns m) :
    regularTransform b δ r = alternatingTransform e B ho
      (fun X : F.OrientedClasses.{p,v,w} μ φ => regularEntry b (supportSigns hn z X).val δ)
      (supportComponent B ho (toRotationDual m r)) := by
  rw [alternatingTransform_component B ho hs,regularTransform]
  let U := (Equiv.ofBijective _ hs).trans (RotationSigns.changeBase (alternating_signature e))
  congr 1
  funext y
  change regularEntry b y.val δ = regularEntry b (U (U.symm y)).val δ
  rw [Equiv.apply_symm_apply]

include hs in
theorem recoverTrace_regularTransform :
    recoverTrace e B ho (regularTransform b δ) =
      fun X : F.OrientedClasses.{p,v,w} μ φ => regularEntry b (supportSigns hn z X).val δ := by
  have he := funext (regularTransform_eq_alternating (b := b) (δ := δ) (e := e) B ho hs)
  rw [he,recoverTrace_transform B ho hs]

namespace RotationModel
variable {hc : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  (M : F.RotationModel hc ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)

theorem measurable_regularTransform (hb : b none = 0) (r : PairSigns m) :
    Measurable (fun g : R.zeroGroup => regularTransform b (M.negativeCoset E hm hm' g).val r) := by
  unfold regularTransform rotationTransform
  exact Finset.measurable_fun_sum _ fun y _ => measurable_const.mul
    (M.measurable_regularSlice E hm hm' hb y.val)

end RotationModel
end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
