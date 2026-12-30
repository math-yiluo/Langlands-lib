import Langlands.Endoscopy.TorusLLC.FiniteFactorCharacter
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Geometric dual torus coordinates over a splitting field -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open TorusPointsTensorGalois NormalizedTwoCocycle.SplittingModule
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra K (AlgebraicClosure F)] [IsScalarTower F K (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "M" => cocharacterLattice (baseChanged F K T)
local notation "D" => latticeRepresentation F K T
local notation "Ω" => AlgebraicClosure F
local notation "ρ" => torusAction F Ω T
local notation "ι" => cocharacterLattice.towerExtension F K Ω T

/-- Evaluate an analytic dual point on an extended cocharacter. -/
def coord (a : AnalyticDual ρ) (ν : M) : ℂˣ := AnalyticDual.coordinates ρ a (ι ν)

/-- The same evaluation in additive coordinates. -/
def readDual (a : AnalyticDual ρ) : M →+ Additive ℂˣ :=
  (AnalyticDual.character ρ a).toAdditiveRight.comp ι

lemma readDual_toMul (a : AnalyticDual ρ) (ν : M) :
    (readDual F K T a ν).toMul = coord F K T a ν := rfl

lemma coord_mul (a b : AnalyticDual ρ) (ν : M) :
    coord F K T (a * b) ν = coord F K T a ν * coord F K T b ν := rfl

lemma coord_inv (a : AnalyticDual ρ) (ν : M) : coord F K T a⁻¹ ν = (coord F K T a ν)⁻¹ := rfl

lemma coord_one (ν : M) : coord F K T 1 ν = 1 := rfl

lemma continuous_coord (ν : M) : Continuous (fun a => coord F K T a ν) :=
  (continuous_apply (ι ν)).comp (continuous_induced_dom (f := AnalyticDual.coordinates ρ))

variable (hs : IsSplitTorus (baseChanged F K T).toGrp)

include hs in
lemma coord_ext {a b : AnalyticDual ρ} (he : ∀ ν, coord F K T a ν = coord F K T b ν) :
    a = b := by
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  obtain ⟨ν, hν⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 m.toAdd
  change AnalyticDual.coordinates ρ a m.toAdd = AnalyticDual.coordinates ρ b m.toAdd
  rw [← hν]
  exact he ν

include hs in
lemma continuous_iff_coord {X : Type*} [TopologicalSpace X] (f : X → AnalyticDual ρ) :
    Continuous f ↔ ∀ ν, Continuous (fun x => coord F K T (f x) ν) := by
  refine ⟨fun h ν => (continuous_coord F K T ν).comp h, fun h => ?_⟩
  apply (continuous_induced_rng (f := AnalyticDual.coordinates ρ)).mpr
  apply continuous_pi
  intro m
  obtain ⟨ν, rfl⟩ := (cocharacterLattice.towerExtension_bijective F K Ω T hs).2 m
  exact h ν

/-- Extend an additive coordinate character uniquely to the geometric dual. -/
def writeDual (h : IsSplitTorus (baseChanged F K T).toGrp) (b : M →+ Additive ℂˣ) :
    AnalyticDual ρ :=
  let e := AddEquiv.ofBijective ι (cocharacterLattice.towerExtension_bijective F K Ω T h)
  (AnalyticDual.character ρ).symm ((b.comp e.symm.toAddMonoidHom).toMultiplicativeLeft)

lemma coord_writeDual (b : M →+ Additive ℂˣ) (ν : M) :
    coord F K T (writeDual F K T hs b) ν = (b ν).toMul := by
  let e := AddEquiv.ofBijective ι (cocharacterLattice.towerExtension_bijective F K Ω T hs)
  change (b (e.symm (e ν))).toMul = _
  rw [AddEquiv.symm_apply_apply]

variable {W : Type} [Group W] [TopologicalSpace W] (projW : W →ₜ* Gal(AlgebraicClosure F/F))
    (q : W →* Gal(K/F))
    (hq : ∀ (w : W) (x : K), projW w (algebraMap K (AlgebraicClosure F) x) = algebraMap K (AlgebraicClosure F) (q w x))

include hs hq in
lemma coord_smul (w : W) (a : AnalyticDual ρ) (ν : M) :
    coord F K T (projW w • a) ν = coord F K T a (cocharacterLattice.galoisRepresentation F K T (q w)⁻¹ ν) := by
  have h := cocharacterLattice.towerExtension_galois F K Ω T hs (q w⁻¹) (projW w⁻¹) (hq w⁻¹) ν
  rw [map_inv q, map_inv projW] at h
  exact congrArg (AnalyticDual.coordinates ρ a) h.symm

include hs hq in
lemma smul_kernel (n : q.ker) (a : AnalyticDual ρ) : projW n • a = a := by
  apply coord_ext F K T hs
  intro ν
  rw [coord_smul F K T hs projW q hq, MonoidHom.mem_ker.mp n.property, inv_one, map_one,
    Module.End.one_apply]

/-- A geometric cocycle evaluated on the finite lattice. -/
def finiteValues (z : ordinaryCocycles ρ projW) (w : W) : D →ₗ[Scalars.{0}] Additive ℂˣ :=
  linearOfAdd (readDual F K T (z.val w))

include hs hq in
lemma finiteValues_mul (z : ordinaryCocycles ρ projW) (x y : W) (d : D) :
    finiteValues F K T projW z (x * y) d = finiteValues F K T projW z x d +
      finiteValues F K T projW z y ((D).ρ (q x)⁻¹ d) := by
  apply Additive.toMul.injective
  change coord F K T (z.val (x * y)) d = coord F K T (z.val x) d *
    coord F K T (z.val y) ((D).ρ (q x)⁻¹ d)
  rw [z.property, coord_mul, coord_smul F K T hs projW q hq]
  rfl

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
