import Langlands.Endoscopy.GeometricTransfer.KRegularRows
import Langlands.Endoscopy.GeometricTransfer.RayBound
import Langlands.Endoscopy.GeometricTransfer.KInversion

/-! # Infinitesimal inversion from real K-space matching on regular rays -/

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
open SimultaneousTransfer
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  (F : Z.Fibers s) (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- Regular matching data along one positive source ray. The transversals,
normalizations and translations need only agree for small positive parameters. -/
structure RayData (v : (KOrbital.invariant C).Ray) where
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  i : I
  p : I → ℝ → Column K
  source : v.point =ᶠ[𝓝[>] (0 : ℝ)] p i
  e : J → Z.E
  q : ∀ j, (Z.upper (e j)).orbital.Ray
  «over» : ∀ j, (q j).Over ((Z.upper (e j)).locus (F.U (Z.top (e j))))
  δ : ∀ j, ℝ → (Z.rows R (e j)).regular
  target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (δ j t).val = (q j).point t
  root : J → ℂˣ
  index : ℕ
  constant : ∀ᶠ t in 𝓝[>] (0 : ℝ), columnIndex C (p i t) = index
  injective : ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun k => p k t)
  transversal : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j a,
    Z.inRow R ⟨e j, δ j t⟩ a ↔ a ∈ Set.range (fun k => p k t)
  determinant : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j k, (root j : ℂ) = Z.rowRoot R ⟨e j, δ j t⟩ (p k t)
  size : Fintype.card I = Fintype.card J
  separate : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ k l, k ≠ l → ∃ (σ : Equiv.Perm J) (a : ℂ), a ≠ 1 ∧
    ∀ j, (Z.rowFactor R ⟨e (σ j), δ (σ j) t⟩ (p k t))⁻¹ *
        Z.rowFactor R ⟨e (σ j), δ (σ j) t⟩ (p l t) =
      a * ((Z.rowFactor R ⟨e j, δ j t⟩ (p k t))⁻¹ * Z.rowFactor R ⟨e j, δ j t⟩ (p l t))
  factor : ∀ j, RealRoot.InverseBounded (fun t => Z.rowFactor R ⟨e j, δ j t⟩ (p i t))

attribute [instance] RayData.fi RayData.fj
variable {F R} {v : (KOrbital.invariant C).Ray} (D : F.RayData R v)
  (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)
  (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)

namespace RayData

def weight (j : D.J) (t : ℝ) : ℂ :=
  (D.index : ℂ) * (Fintype.card D.I : ℂ)⁻¹ * (D.root j : ℂ)⁻¹ *
    (Z.rowFactor R ⟨D.e j, D.δ j t⟩ (D.p D.i t))⁻¹

theorem matrices : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ M : FiniteBlock D.I D.J,
    ∀ j, Z.Presents R ⟨D.e j, D.δ j t⟩ (fun k => D.p k t) M j ∧
      M.inverseCoeff D.i j = D.weight j t := by
  filter_upwards [D.injective, D.transversal, D.determinant, D.separate, D.constant]
    with t hi hp hr hs hc
  obtain ⟨M, hM⟩ := Z.exists_block R (fun j => ⟨D.e j, D.δ j t⟩) (fun k => D.p k t)
    hi hp D.root hr D.size hs
  refine ⟨M, fun j => ⟨hM j, ?_⟩⟩
  obtain ⟨h₁, h₂, h₃⟩ := (hM j).2.2 D.i
  rw [FiniteBlock.inverseCoeff, weight, h₃, hc, h₁, hr j D.i, h₂]

include ht in
theorem formula (x : KOrbital.I C) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
    (KOrbital.invariant C).tests.eval (v.point t) x =
      ∑ j, D.weight j t * (Z.upper (D.e j)).orbital.tests.eval ((D.q j).point t) (L (D.e j) x) := by
  filter_upwards [D.matrices, D.source, D.target] with t hM hv hq
  obtain ⟨M, hm⟩ := hM
  let f := fun k => (KOrbital.invariant C).tests.eval (D.p k t) x
  have he (j : D.J) : (Z.upper (D.e j)).orbital.tests.eval ((D.q j).point t) (L (D.e j) x) =
      M.forward f j := by
    rw [← hq j]
    exact (Z.enumerates R (hm j).1).eval (ht (D.e j)) x
  rw [hv]
  refine (congrFun (M.left f).symm D.i).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hm j).2, he j]

/-- Matching on tests determines the whole inverse germ with bounded weights. -/
def inversion (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) :
    ArchOrbital.Ray.Inversion (A := KOrbital.invariant C) (B := fun e => (Z.upper e).orbital)
      (fun e => (Z.upper e).locus (F.U (Z.top e))) L v where
  Row := D.J
  datum := D.e
  target := D.q
  «over» := D.«over»
  weight := D.weight
  bound j := (D.factor j).weight ((D.index : ℂ) * (Fintype.card D.I : ℂ)⁻¹ * (D.root j : ℂ)⁻¹)
  formula := D.formula L ht

end RayData

variable (F R) {A : Type} (rays : A → (KOrbital.invariant C).Ray)
  («over» : ∀ a, (rays a).Over (KOrbital.locus (KOrbital.stableClass K s)))
  (separates : Function.Injective (ArchOrbital.Ray.coordinates rays «over»))
  (data : ∀ a, F.RayData R (rays a))

/-- Input for the jet argument obtained from the rational representatives along
separating source directions. -/
def directionsOfRows (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) : F.Directions L where
  D := A
  ray := rays
  «over» := «over»
  separates := separates
  inverse a := (data a).inversion L ht

end Langlands.Endoscopy.GeometricTransfer.KDiagram.Fibers
