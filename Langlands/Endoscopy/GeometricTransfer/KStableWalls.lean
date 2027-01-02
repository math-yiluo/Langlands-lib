import Langlands.Endoscopy.GeometricTransfer.RealCuspWalls
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyExpansion
import Langlands.Endoscopy.GeometricTransfer.KCuspRows

/-! # Stable cuspidal regularity from proper rows and local wall charts -/

noncomputable section
open Set Filter Topology Asymptotics
open scoped ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer Transfer.Archimedean RealCusp RealStable ArchOrbital.Chamber
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable ArchOrbital.Chamber
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C) (e : Z.E)

/-- An evaluation read by one of the two kinds of proper restriction. -/
def LowerRow (q : Regular (Z.upper e).φ) : Prop :=
  (∃ r p, Reads (Z.restrict e r).toLinearMap p q) ∨
    ∃ r p, Reads (Z.auxRestrict e r).toLinearMap p q

variable {Z e}

theorem LowerRow.zero {q : Regular (Z.upper e).φ} (h : Z.LowerRow e q)
    {y : (Z.upper e).SI} (hy : y ∈ Z.diagram.stableCuspidal e) :
    (Z.upper e).orbital.tests.eval q y = 0 := by
  obtain ⟨hr, hi⟩ := (Z.mem_stableCuspidal e y).mp hy
  rcases h with ⟨r, p, b, hb⟩ | ⟨r, p, b, hb⟩
  · apply mul_left_cancel₀ b.ne_zero
    rw [← hb, ContinuousLinearMap.coe_coe, hr, map_zero, mul_zero]
  · apply mul_left_cancel₀ b.ne_zero
    rw [← hb, ContinuousLinearMap.coe_coe, hi, map_zero, mul_zero]

variable (Z e)

/-- A local chamber system centred at a wall point of the target. Its
nonelliptic directions see proper rows arbitrarily near the centre. -/
structure WallCharts where
  D : Type
  [finite : Finite D]
  charts : D → (Z.upper e).orbital.Chamber
  family : EllipticFamily charts
  lower : ∀ d z, (∀ i, (family.piece i).weight d z = 0) →
    ∃ᶠ t in 𝓝[>] (0 : ℝ), Z.LowerRow e ((charts d).point z t)
  i : family.I
  [dim : FiniteDimensional ℝ (family.piece i).base.E]
  sectors : (family.piece i).Sectors
  jump : family.Jump sectors

attribute [local instance] WallCharts.finite WallCharts.dim
variable {Z e} (A : Z.WallCharts e)

theorem WallCharts.flat {y : (Z.upper e).SI} (hy : y ∈ Z.diagram.stableCuspidal e) :
    A.family.FlatOutside y := by
  intro d z hz
  let r := (A.charts d).ray z
  refine RayJet.flat_of_frequently (g := 0) (r.smooth y) (fun _ => isLittleO_zero _ _) ?_
  exact ((A.lower d z hz).and_eventually (r.evaluates y)).mono fun _ ht =>
    ht.2.trans (ht.1.zero hy)

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Compare each side with a local sector, using a common scale and a
surjective map of tangent spaces. Agreement on accumulating germs suffices. -/
def WallCharts.Compare (y : (Z.upper e).SI) (x : U) (f g : U → ℂ) : Prop :=
  ∃ (M : (A.family.piece A.i).base.E →ₗ[ℝ] U) (a : ℂ), Function.Surjective M ∧ a ≠ 0 ∧
    ∃ c d, A.sectors.walls.Meet c d ∧
      Cayley.Patch (A.sectors.extend c y) f M x a ∧ Cayley.Patch (A.sectors.extend d y) g M x a

variable {A} {y : (Z.upper e).SI} {x : U} {f g : U → ℂ}

theorem WallCharts.Compare.derivative (h : A.Compare y x f g)
    (hy : y ∈ Z.diagram.stableCuspidal e) (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x)
    (n : ℕ) : iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  obtain ⟨M, a, hm, ha, c, d, hcd, hc, hd⟩ := h
  have he := A.family.adjacent A.sectors A.jump (A.flat hy) n c d hcd
  ext u
  choose v hv using fun i => hm (u i)
  have ht := hc.derivative (contDiffAt_infty.mp (A.sectors.smooth c y) n)
    (contDiffAt_infty.mp hf n) v
  have ht' := hd.derivative (contDiffAt_infty.mp (A.sectors.smooth d y) n)
    (contDiffAt_infty.mp hg n) v
  rw [Cayley.line_at (contDiffAt_infty.mp (A.sectors.smooth c y) n), he,
    ← Cayley.line_at (contDiffAt_infty.mp (A.sectors.smooth d y) n), ht',
    show M ∘ v = u from funext hv] at ht
  exact mul_left_cancel₀ ha ht.symm

universe t
variable {m : Z.diagram.Rows} {X : Coordinates.{0,0,0,t} Z.diagram m} (P : X.Patch)

/-- Signed target evaluations on the regular part of one branch, with
recentered comparison data at the simple walls of the arrangement. -/
structure StableSectors (k : Fin P.count) where
  e : Z.E
  [dim : FiniteDimensional ℝ (P.branch k).Target]
  walls : Walls (P.branch k).Target
  pieces : (Z.upper e).SI → walls.Pieces
  formula : ∀ z : Z.diagram.Elliptic, ∀ᶠ v in 𝓝 (0 : (P.branch k).Target),
    v ∈ (P.branch k).targetRegular → v ∈ walls.regular ∧
      (pieces (z e)).read v = (P.branch k).targetSign v * P.stable k z v
  compare : ∀ z, ∀ v ∈ (pieces z).U ∩ walls.simple, ∀ c d, c ≠ d →
    v ∈ closure (walls.sector c) → v ∈ closure (walls.sector d) →
    ∃ A : Z.WallCharts e, A.Compare z v ((pieces z).value c) ((pieces z).value d)

variable {P}

theorem StableSectors.regular (S : ∀ k, StableSectors P k)
    {z : Z.diagram.Elliptic} (hz : z ∈ Z.diagram.cuspidalTarget) : P.StableRegular z := by
  intro k
  let T := S k
  let _ := T.dim
  have hy := (Submodule.mem_pi.mp hz T.e (mem_univ _)).1
  apply (T.pieces (z T.e)).smoothAlong _ (T.formula z)
  intro v hv c d hc hd n
  by_cases he : c = d
  · rw [he]
  obtain ⟨A, hA⟩ := T.compare _ v hv c d he hc hd
  have hU := (T.pieces (z T.e)).isOpen.mem_nhds hv.1
  exact hA.derivative hy (((T.pieces _).smooth c).contDiffAt hU)
    (((T.pieces _).smooth d).contDiffAt hU) n

end Langlands.Endoscopy.GeometricTransfer.KDiagram
