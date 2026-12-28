import Langlands.Endoscopy.Real.ProductRealRotationTwistedSum

/-! # Characterization by the twisted related sums -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame

open EllipticPlanes EllipticCohomology TorusCocycle SignBlock
open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open EllipticCorner (alternating)
open EllipticCross (blockFactor)
open EllipticSliced (relatedSum compare_sums)
open EvenOrthogonal (Half)

universe v w p
variable {m : ℕ} {z t : PairSigns m} {d : ℝˣ} {e : Chart d z} {b : Half m → ℕ}
  {u : CompactElliptic m}
variable {s : Shape} {hn : s.NO = 2 * (m + 1)} {χ : RealWeil →* ℤˣ}
  {φ : OrthogonalSection m χ} {n : ℕ} (B : OrthogonalBlocks φ.toFull (Fin n))
  (ho : Nonempty (OrderedPresentation hn φ))
local notation "Ω" => B.family.SOEven (And.left (orthogonalBlockCentralizer φ.toFull B))
variable {A : Type p} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {F : Frame R 𝔥 P s} {μ : Measure R.zeroGroup}
  (hs : Function.Bijective (fun X : F.OrientedClasses.{p,v,w} μ φ => supportSigns hn z X))

/-- The twisted comparison in chamber coordinates, tested on every section of each
auxiliary sign assignment. -/
def TwistedComparison (e : Chart d z) (B : OrthogonalBlocks φ.toFull (Fin n))
    (ho : Nonempty (OrderedPresentation hn φ)) (t : PairSigns m) (b : Half m → ℕ)
    (u : CompactElliptic m) (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) : Prop :=
  ∀ (r : PairSigns m) (c : EllipticSum.Section r),
    alternatingTransform e B ho f (supportComponent B ho (toRotationDual m r)) =
      relatedSum c (blockFactor (alternating m) t r u) b u

include hs in
theorem alternatingTransform_injective :
    Function.Injective (alternatingTransform (F := F) (μ := μ) e B ho :
      (F.OrientedClasses.{p,v,w} μ φ → ℂ) → Ω → ℂ) := by
  intro f g h
  funext X
  rw [← alternatingTransform_inversion B ho hs f X, h, alternatingTransform_inversion B ho hs]

variable {j : Chart d t} (J : ComplexChart j) {δ : EvenOrthogonal.full m d}
  (hb : b none = 0) (hδ : J.Realizes δ u)
  (hu : Function.Injective (eigenvalues (includeCircle m u)))

include hs hb hδ hu in
theorem twistedComparison_twistedValue :
    TwistedComparison e B ho t b u (fun X : F.OrientedClasses.{p,v,w} μ φ => twistedValue hn z t b u X) := by
  intro r c'
  obtain ⟨g,y,hy⟩ := EllipticSum.representatives J realEllipticWeyl hδ
  obtain ⟨c⟩ := EllipticSum.exists_section realEllipticWeylSum t
  exact (alternatingTransform_twisted (e := e) B ho hs J r hb c hδ g y hy).trans
    (compare_sums realEllipticWeylSum realEllipticConnected realEllipticCross c c'
      (alternating m) b hb hu y (fun v i => EllipticSum.conjugate_coordinates J hδ (hy v).1 (hy v).2 i))

include hs hb hδ hu in
theorem twistedComparison_iff (f : F.OrientedClasses.{p,v,w} μ φ → ℂ) :
    TwistedComparison e B ho t b u f ↔ f = twistedValue hn z t b u := by
  have ht := twistedComparison_twistedValue (e := e) B ho hs J hb hδ hu
  refine ⟨fun hf => ?_, fun he => he.symm ▸ ht⟩
  apply alternatingTransform_injective (e := e) B ho hs
  funext i
  obtain ⟨v,rfl⟩ := (supportComponent B ho).surjective i
  obtain ⟨r,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range v
  obtain ⟨c⟩ := EllipticSum.exists_section realEllipticWeylSum r
  exact (hf r c).trans (ht r c).symm

theorem TwistedComparison.relatedSum_eq {f : F.OrientedClasses.{p,v,w} μ φ → ℂ}
    (hf : TwistedComparison e B ho t b u f) {r r' : PairSigns m}
    (c : EllipticSum.Section r) (c' : EllipticSum.Section r') (hr : r = r' ∨ r = -r') :
    relatedSum c (blockFactor (alternating m) t r u) b u =
      relatedSum c' (blockFactor (alternating m) t r' u) b u := by
  rw [← hf r c, ← hf r' c', toRotationDual_eq_iff.mpr hr]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
