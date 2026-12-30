import Langlands.Endoscopy.GeometricTransfer.KMatrixRows
import Langlands.Endoscopy.GeometricTransfer.KCharacterRay
import Langlands.Endoscopy.GeometricTransfer.KDecomposition

/-! # Inversion along rays from compatible elliptic data -/

noncomputable section
open Filter Asymptotics
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Topology Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KFrame RealPhase Langlands.Weil.Archimedean Parameter
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E) {J : Type} (δ : J → Z.RegularRow R) (r : Column K)

/-- Pointwise existence of a common set of rational representatives and a
matrix torus realizing the normalized compatible rows. -/
def HasMatrixRows : Prop := ∃ (p : K.points) (m : RegularModel (K.θ p.1) p.2)
    (hθ : FiniteGeometricOuterOrder (K.θ p.1)) (I : Type) (a : I → Column K) (i : I)
    (B : Z.OrbitRows R p m hθ a δ) (E : m.EnclosingTorus)
    (W : OrbitRows.CoverColumns m hθ E a) (L : Data.TwistedMatrixLGroup RealWeil)
    (α : RealWeil → ComplexGL L.n) (X : (enclosingPresentation m hθ E).Difference)
    (T : X.MatrixTorus L) (Q : ReferenceSection L (enclosingPresentation m hθ E).source T.u T.θ)
    (s : Bool) (G : Data.EndoscopicDatum L α), a i = r ∧ W.MatrixRows T Q B s G

theorem HasMatrixRows.inverse {Z : KDiagram C} {R : ∀ e i, (C i).Rows (Z.upper e).E}
    [Fintype J] {δ : J → Z.RegularRow R} {r : Column K} (h : Z.HasMatrixRows R δ r)
    (c : K.family.Index) : ∃ w : J → ℂ,
      (∀ j, ‖w j‖ ≤ Z.inverseBound R δ r (fun j => Z.commonRoot R c (δ j).1) j) ∧
      Z.Recovers R δ r w := by
  obtain ⟨p, m, hθ, I, a, i, B, E, W, L, α, X, T, Q, s, G, rfl, hG⟩ := h
  exact hG.boundedInverse i c

/-- Target directions are fixed. Orbit representatives, torus coordinates and
row selections may vary at every sufficiently small positive parameter. -/
structure MatrixRay (U : ∀ e, Set (Z.upper e).orbital.X) (v : (KOrbital.invariant C).Ray) where
  J : Type
  [finite : Fintype J]
  e : J → Z.E
  q : ∀ j, (Z.upper (e j)).orbital.Ray
  «over» : ∀ j, (q j).Over (U (e j))
  δ : ∀ j, ℝ → (Z.rows R (e j)).regular
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (δ j t).val = (q j).point t
  rows : ∀ᶠ t in 𝓝[>] (0 : ℝ), Z.HasMatrixRows R (fun j => ⟨e j, δ j t⟩) (v.point t)
  index : ∃ n : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), columnIndex C (v.point t) ≤ n
  factor : ∀ j, RealRoot.InverseBounded (fun t => Z.rowFactor R ⟨e j, δ j t⟩ (v.point t))

attribute [instance] MatrixRay.finite
variable {Z R} {U : ∀ e, Set (Z.upper e).orbital.X} {v : (KOrbital.invariant C).Ray}
  (D : Z.MatrixRay R U v) (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)

namespace MatrixRay
open private CharacterRay.norm_le from Langlands.Endoscopy.GeometricTransfer.KCharacterRay

/-- The same bounded coefficients work simultaneously for all matching maps
and all tests at every sufficiently small positive parameter. -/
theorem coefficients : ∃ w : D.J → ℝ → ℂ,
    (∀ j, w j =O[𝓝[>] (0 : ℝ)] fun _ => (1 : ℝ)) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Z.Recovers R (fun j => ⟨D.e j, D.δ j t⟩) (v.point t) (fun j => w j t) := by
  let row (t : ℝ) (j : D.J) : Z.RegularRow R := ⟨D.e j, D.δ j t⟩
  let root (j : D.J) := Z.commonRoot R (v.point 1).1 (D.e j)
  let good (t : ℝ) (w : D.J → ℂ) :=
    (∀ j, ‖w j‖ ≤ Z.inverseBound R (row t) (v.point t) root j) ∧ Z.Recovers R (row t) (v.point t) w
  let w (t : ℝ) : D.J → ℂ := if h : ∃ u, good t u then h.choose else 0
  have hw : ∀ᶠ t in 𝓝[>] (0 : ℝ), good t (w t) := by
    filter_upwards [D.rows] with t hr
    have h : ∃ u, good t u := hr.inverse (v.point 1).1
    rw [show w t = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨fun j t => w t j, fun j => ?_, hw.mono fun _ h => h.2⟩
  obtain ⟨n, hn⟩ := D.index
  obtain ⟨b, hb⟩ := isBigO_iff.mp ((D.factor j).weight ((n : ℂ) * (root j : ℂ)⁻¹))
  refine isBigO_iff.mpr ⟨b, ?_⟩
  filter_upwards [hw, hn, hb] with t h hi ht
  exact (h.1 j).trans ((CharacterRay.norm_le hi (root j : ℂ)⁻¹
    (Z.rowFactor R (row t j) (v.point t))⁻¹).trans ht)

/-- A bounded inverse in the prescribed directions. -/
def inversion (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) :
    ArchOrbital.Ray.Inversion (A := KOrbital.invariant C) (B := fun e => (Z.upper e).orbital)
      U L v where
  Row := D.J
  datum := D.e
  target := D.q
  «over» := D.«over»
  weight := D.coefficients.choose
  bound := D.coefficients.choose_spec.1
  formula x := by
    filter_upwards [D.coefficients.choose_spec.2, D.target] with t hw hq
    refine (hw (fun e => (L e).toLinearMap) ht x).trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hq j]
    rfl

end MatrixRay

namespace Fibers
open scoped ArchOrbital.Chamber
variable {s : K.points} (F : Z.Fibers s) {A : Type} (charts : A → (KOrbital.invariant C).Chamber)
  (hS : ∀ a (u : (charts a).Ω), ((charts a).ray u).Over (KOrbital.locus (KOrbital.stableClass K s)))
  (full : ∀ x, (∀ a n, RayJet.homogeneous ((charts a).extend x) n = 0) →
    (KOrbital.invariant C).localize (KOrbital.locus (KOrbital.stableClass K s)) x = 0)
  (data : ∀ a (u : (charts a).Ω), Z.MatrixRay R (fun e => (Z.upper e).locus (F.U (Z.top e)))
    ((charts a).ray u))

include charts hS full data in
/-- Injectivity of transfer on the local test quotient from an open family of
chamber directions with compatible matrix rows. -/
theorem localTests_injective_of_matrix (H : F.Matching L)
    (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) :
    Function.Injective (F.localTests L H) := by
  let P : F.Directions L := ArchOrbital.Chamber.directions charts hS full
    (fun a u => (data a u).inversion L ht)
  exact F.localTests_injective L H P

end Fibers
end Langlands.Endoscopy.GeometricTransfer.KDiagram
