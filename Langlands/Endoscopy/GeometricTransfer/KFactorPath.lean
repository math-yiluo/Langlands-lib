import Langlands.Endoscopy.GeometricTransfer.KMatrixRay
import Langlands.Endoscopy.GeometricTransfer.KGeometricIndex
import Langlands.Endoscopy.GeometricTransfer.KRootChart

/-! # Bounds on compatible rows from the relative factor along a path -/

noncomputable section
open Filter
open scoped Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer

namespace RealRoot
open RealPhase RealCycles.Relative
universe u v

/-- Unitary χ-data on every root field. -/
def UnitaryRoots (r : RootProduct ℝ) : Prop := ∀ i z, ‖((r.term i).χ z : ℂ)‖ = 1

theorem UnitaryRoots.norm {r : RootProduct ℝ} (h : UnitaryRoots r) : ‖(r.deltaII : ℂ)‖ = 1 := by
  rw [RootProduct.deltaII, Units.coe_prod, norm_prod]
  exact Finset.prod_eq_one fun i _ => h i _

theorem Branch.unitaryRoots {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Branch.{u,v} E) (h : b.Valid) (x : E) (hx : b.Regular x) :
    UnitaryRoots (b.product h x hx) := by
  intro i z
  change ‖((RealPhase.phase z : Circle) : ℂ)‖ = 1
  simp

/-- The relative formula on a positive germ in a fixed system of logarithmic coordinates.
The varying roots need only be given on this germ. -/
structure FactorPath (δ : ℝ → ℂ) where
  M : Type
  N : Type
  [groupM : CommGroup M]
  [groupN : CommGroup N]
  [freeM : Module.Free ℤ (Additive M)]
  [finiteM : Module.Finite ℤ (Additive M)]
  [freeN : Module.Free ℤ (Additive N)]
  [finiteN : Module.Finite ℤ (Additive N)]
  P : Arrow M N
  E : Type u
  [groupE : NormedAddCommGroup E]
  [spaceE : NormedSpace ℝ E]
  A : P.Arc E
  p : ℝ → E
  limit : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝 0)
  c : ℂˣ
  ref : RootProduct ℝ
  s : Bool
  relative : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ r : RootProduct ℝ, UnitaryRoots r ∧
    δ t = (↑(c * orient s (r.deltaII / ref.deltaII * (A.joint (p t)).term.value⁻¹)) : ℂ)

namespace FactorPath
attribute [instance] groupM groupN freeM finiteM freeN finiteN groupE spaceE
variable {δ : ℝ → ℂ} (D : FactorPath δ)

/-- Drop the unitary numerator of the relative root product. -/
def reduced (x : D.E) : ℂˣ :=
  D.c * orient D.s (1 / D.ref.deltaII * (D.A.joint x).term.value⁻¹)

theorem norm_eq : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖δ t‖ = ‖(D.reduced (D.p t) : ℂ)‖ := by
  filter_upwards [D.relative] with t ht
  obtain ⟨r, hr, he⟩ := ht
  rw [he, reduced]
  cases D.s <;> simp [orient, div_eq_mul_inv, Units.val_inv_eq_inv_val, hr.norm]

theorem continuous_inverse : Continuous (fun x => (D.reduced x : ℂ)⁻¹) := by
  unfold reduced
  cases D.s
  · simp only [orient, Bool.false_eq_true, ↓reduceIte, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    exact continuous_const.mul (continuous_const.mul D.A.smooth.continuous)
  · simp only [orient, ↓reduceIte, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    exact continuous_const.mul (continuous_const.mul
      (by simpa only [Units.val_inv_eq_inv_val] using D.A.smooth_inverse.continuous))

theorem bound (D : FactorPath δ) : InverseBounded δ := by
  have h := (D.continuous_inverse.norm.tendsto 0).comp D.limit
  refine ⟨‖(D.reduced 0 : ℂ)⁻¹‖ + 1, ?_⟩
  filter_upwards [D.norm_eq, h.eventually (gt_mem_nhds (lt_add_one _))] with t he ht
  rw [norm_inv, he, ← norm_inv]
  exact ht.le

end FactorPath
end RealRoot

namespace KDiagram
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable
set_option maxHeartbeats 1500000
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {J : Type}
  {U : ∀ e, Set (Z.upper e).orbital.X} {v : (KOrbital.invariant C).Ray}
  {e : J → Z.E} {δ : ∀ j, ℝ → (Z.rows R (e j)).regular}

theorem HasMatrixRows.index_bound
    (rows : ∀ᶠ t in 𝓝[>] (0 : ℝ), Z.HasMatrixRows R (fun j => ⟨e j, δ j t⟩) (v.point t)) :
    ∃ n : ℕ, ∀ᶠ t in 𝓝[>] (0 : ℝ), columnIndex C (v.point t) ≤ n := by
  have hn : Nonempty J := by
    obtain ⟨t, p, m, hθ, I, a, i, B, _⟩ := rows.exists
    exact ⟨B.base⟩
  obtain ⟨j⟩ := hn
  obtain ⟨d, hd⟩ := Z.columnIndex_bound R (e j)
  refine ⟨d, ?_⟩
  filter_upwards [rows] with t ht
  obtain ⟨p, m, hθ, I, a, i, B, E, W, L, α, X, T, Q, s, G, hi, _⟩ := ht
  exact hd (δ j t) _ ((B.reps j _).mpr ⟨i, hi⟩)

/-- Assemble a ray from compatible rows and pointwise relative formulas. -/
def MatrixRay.ofPaths [Fintype J] (e : J → Z.E) (q : ∀ j, (Z.upper (e j)).orbital.Ray)
    (hover : ∀ j, (q j).Over (U (e j))) (δ : ∀ j, ℝ → (Z.rows R (e j)).regular)
    (target : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ j, (δ j t).val = (q j).point t)
    (rows : ∀ᶠ t in 𝓝[>] (0 : ℝ), Z.HasMatrixRows R (fun j => ⟨e j, δ j t⟩) (v.point t))
    (paths : ∀ j, RealRoot.FactorPath (fun t => Z.rowFactor R ⟨e j, δ j t⟩ (v.point t))) :
    Z.MatrixRay R U v where
  J := J
  e := e
  q := q
  «over» := hover
  δ := δ
  target := target
  rows := rows
  index := HasMatrixRows.index_bound rows
  factor j := (paths j).bound

end KDiagram
end Langlands.Endoscopy.GeometricTransfer
