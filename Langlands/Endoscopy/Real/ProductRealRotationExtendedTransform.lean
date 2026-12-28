import Langlands.Endoscopy.Real.ProductRealRotationExtensionLabels
import Langlands.Endoscopy.Real.ProductRealRotationSimultaneous

/-! # Comparison and inversion for arbitrary choices of character extensions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle RotationDatum SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticClifford EllipticFrame EllipticKilling EllipticSpin
attribute [local instance] RotationDatum.galoisAction

universe p v w
variable {s : Shape} {m : ℕ} {hn : s.NO = 2 * (m + 1)} {k : s.I → ℕ} {C : Chamber s k}
  {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {n : ℕ} {z t : PairSigns m}
  {d : ℝˣ} {e : Chart d z} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ)) {Y : FullSigns hn φ C}
  {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
local notation "b₀" => stableWeight (C.descending hn) - torusRho m

/-- One independent extension of the kernel character for each oriented class. -/
abbrev RowExtensions (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (Y : FullSigns hn φ C)
    (z : PairSigns m) :=
  (X : F.OrientedClasses.{p,v,w} μ φ) →
    ComponentExtension (parameterComponent φ.toFull) (extensionLabel Y z X)

/-- Specify the component character of the corresponding torus extension in each row. -/
def rowExtensionsEquiv (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) (Y : FullSigns hn φ C)
    (z : PairSigns m) : RowExtensions.{p,v,w} F μ Y z ≃ (F.OrientedClasses.{p,v,w} μ φ → ℤˣ →* ℂˣ) :=
  Equiv.piCongrRight fun X => (extensionEquiv Y z X).trans (ellipticExtensions _ rfl).symm

variable (ρ : RowExtensions.{p,v,w} F μ Y z) (a : ℤˣ)
local notation "ν" => rowExtensionsEquiv F μ Y z ρ

/-- The extension is evaluated over the component opposite to the dual test element. -/
def extendedValue (ρ : RowExtensions.{p,v,w} F μ Y z) (a : ℤˣ) (t : PairSigns m)
    (u : CompactElliptic m) (X : F.OrientedClasses.{p,v,w} μ φ) : ℂ :=
  extendedEntry t u (supportSigns hn z X).val (extensionEquiv Y z X (ρ X)) a⁻¹

/-- Test the array on the full centralizer above a fixed component. -/
def extendedTransform (ρ : RowExtensions.{p,v,w} F μ Y z) (a : ℤˣ) (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) (r : PairSigns m) : ℂ :=
  ∑ᶠ X, ((ρ X).val (Y.equiv (r,a))).val * f X

theorem extendedValue_eq (u : CompactElliptic m) (X : F.OrientedClasses.{p,v,w} μ φ) :
    extendedValue ρ a t u X = ((ν) X a⁻¹).val * twistedValue hn z t b₀ u X :=
  extendedEntry_eq u _ _ _

theorem extendedTransform_value (u : CompactElliptic m) (r : PairSigns m) :
    extendedTransform ρ a (extendedValue ρ a t u) r =
      alternatingTransform e B ho (fun X : F.OrientedClasses.{p,v,w} μ φ => twistedValue hn z t b₀ u X)
        (supportComponent B ho (toRotationDual m r)) := by
  exact finsum_congr fun X => opposite_entry (t := t) e B ho Y X (ρ X) r a u

private theorem factor_unit (x y f : ℂ) (c : ℤˣ →* ℂˣ) (a : ℤˣ)
    (h : x * (c a⁻¹).val = y) : x * f = y * ((c a).val * f) := by
  rw [← h,← mul_assoc, mul_assoc x (c a⁻¹).val,← Units.val_mul,← map_mul,inv_mul_cancel,
    map_one,Units.val_one,mul_one]

theorem extendedTransform_eq (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) (r : PairSigns m) :
    extendedTransform ρ a f r =
      alternatingTransform e B ho (fun X => ((ν) X a).val * f X)
        (supportComponent B ho (toRotationDual m r)) := by
  exact finsum_congr fun X => factor_unit _ _ _ ((ν) X) a (opposite_component e B ho Y X (ρ X) r a)

variable (hs : Function.Bijective (fun X : F.OrientedClasses.{p,v,w} μ φ => supportSigns hn z X))

include e B ho hs in
theorem extendedTransform_injective : Function.Injective (extendedTransform ρ a) := by
  intro f g hfg
  have he : (fun X => ((ν) X a).val * f X) = (fun X => ((ν) X a).val * g X) := by
    apply alternatingTransform_injective (e := e) B ho hs
    funext i
    obtain ⟨v,rfl⟩ := (supportComponent B ho).surjective i
    obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range v
    exact (extendedTransform_eq (e := e) B ho ρ a f r).symm.trans
      ((congrFun hfg r).trans (extendedTransform_eq (e := e) B ho ρ a g r))
  funext X
  exact mul_left_cancel₀ ((ν) X a).ne_zero (congrFun he X)

variable [NeZero m] {E : ComplexChart e} {j : Chart d (alternating m)} {J : ComplexChart j}
  {L : Module.Dual ℂ (algebra m)} {i : Chart d t} {I : ComplexChart i}
  {δ : EvenOrthogonal.full m d} {u : CompactElliptic m}
  (hL : C.StableSource hn E J L) (η : PairSigns m → EllipticSplitting.H1 (diagram m) →* ℂˣ)
  (hδ : I.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u)))

include B ho hs hL hδ hu in
theorem extendedTransform_factored (ρ : RowExtensions.{p,v,w} F μ Y z) :
    C.FactoredComparison hn E J L η t δ u (extendedTransform ρ a (extendedValue ρ a t u)) := by
  rw [hL.factoredComparison_iff η hδ hu,hL.shiftedWeight_eq]
  intro r c
  rw [extendedTransform_value (e := e) B ho]
  exact twistedComparison_twistedValue (e := e) B ho hs I (show (b₀) none = 0 from rfl) hδ hu r c

include B ho hs hL hδ hu in
theorem extendedTransform_factored_iff (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) :
    C.FactoredComparison hn E J L η t δ u (extendedTransform ρ a f) ↔
      f = extendedValue ρ a t u := by
  have hv := extendedTransform_factored B ho a hs hL η hδ hu ρ
  refine ⟨fun hf => ?_,fun h => h.symm ▸ hv⟩
  apply extendedTransform_injective (e := e) B ho ρ a hs
  funext r
  obtain ⟨c⟩ := EllipticSum.exists_section realEllipticWeylSum r
  rw [hL.factoredComparison_iff η hδ hu] at hf hv
  exact (hf r c).trans (hv r c).symm

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
