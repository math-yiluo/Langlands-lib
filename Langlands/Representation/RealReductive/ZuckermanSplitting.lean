import Langlands.Representation.RealReductive.ZuckermanCentralCharacter
import Langlands.Representation.RealReductive.HighestWeightVermaTensorSplitting
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # Central splittings on Zuckerman cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- A split quotient for both actions with projector coming from the center. -/
def GKModule.HasCentralSplitting (M : GKModule.{u,v,w} R) (N : GKModule.{u,v,w'} R)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∃ (p : M.Space →ₗ[ℂ] N.Space) (s : N.Space →ₗ[ℂ] M.Space) (e : R.envelopingCenter),
    χ e = 1 ∧ M.IsIntertwiner N p ∧ N.IsIntertwiner M s ∧
    (∀ y, p (s y) = y) ∧ ∀ x, s (p x) = lift ℂ M.lieAction e.val x

namespace Zuckerman

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  {W : Type w'} [AddCommGroup W] [Module ℂ W]
  {ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W}
  (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)

/-- Package both actions on Zuckerman cohomology as a `GKModule`. -/
abbrev gkModule (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (s : LieSubalgebra ℂ R.kAlgebra) (n : ℕ) : GKModule R where
  Space := space π s n
  compactAction := groupAction π s n
  lieAction := lieAction π s n
  compatible := (pairModule π s n).isGKModule

/-- Postcomposition of representative functions with a linear map. -/
def mapFunctions (R : RealReductiveGroup A G) (T : V →ₗ[ℂ] W) :
    functions R V →ₗ[ℂ] functions R W where
  toFun f := ⟨fun k => T (f.val k), by
    obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
    exact ⟨E, inferInstance, T.comp p, x, fun _ => rfl⟩⟩
  map_add' f g := functions_ext fun _ => map_add T _ _
  map_smul' c f := functions_ext fun _ => map_smul T _ _

variable (T : V →ₗ[ℂ] W) (hT : ∀ X v, T (ρ X v) = σ X (T v))

@[simp] theorem mapFunctions_apply (f : functions R V) (k : R.maximalCompact) :
    (mapFunctions R T f).val k = T (f.val k) := rfl

theorem leftLie_mapFunctions (X : R.kAlgebra) (f : functions R V) :
    leftLie R W X (mapFunctions R T f) = mapFunctions R T (leftLie R V X f) := by
  obtain ⟨E, _, p, x, rfl⟩ := exists_coeff f
  change leftLie R W X (coeff E (T.comp p) x) = _
  rw [leftLie_coeff, leftLie_coeff]
  rfl

include hT in
theorem diagonal_mapFunctions (X : R.kAlgebra) (f : functions R V) :
    diagonal σ X (mapFunctions R T f) = mapFunctions R T (diagonal ρ X f) := by
  apply functions_ext
  intro k
  simp only [diagonal_apply, leftLie_mapFunctions, mapFunctions_apply, map_add, hT]

/-- The Zuckerman map induced by a Lie intertwiner. -/
def mapSpace (hT : ∀ X v, T (ρ X v) = σ X (T v)) : space ρ t q →ₗ[ℂ] space σ t q :=
  onCohomology t q (mapFunctions R T) (diagonal_mapFunctions T hT)

section Composition

variable {L M N : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ M} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ N}
  (s : LieSubalgebra ℂ L) (n : ℕ) {P : M →ₗ[ℂ] N} {S : N →ₗ[ℂ] M}
  (hP : ∀ X m, π' X (P m) = P (π X m)) (hS : ∀ X m, π X (S m) = S (π' X m))

theorem onCohomology_commute {B : Module.End ℂ M} {C : Module.End ℂ N}
    (hB : ∀ X m, π X (B m) = B (π X m)) (hC : ∀ X m, π' X (C m) = C (π' X m))
    (he : ∀ m, P (B m) = C (P m)) (x : relativeLieAlgebraCohomology π s n) :
    onCohomology s n P hP (onCohomology s n B hB x) =
      onCohomology s n C hC (onCohomology s n P hP x) := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s n).mkQ_surjective x
  simp only [onCohomology_mkQ]
  apply congrArg (relativeCoboundaries π' s n).mkQ
  exact cocycles_ext s n fun y => he (z.val y)

theorem onCohomology_leftInverse (he : ∀ m, S (P m) = m)
    (x : relativeLieAlgebraCohomology π s n) :
    onCohomology s n S hS (onCohomology s n P hP x) = x := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s n).mkQ_surjective x
  simp only [onCohomology_mkQ]
  apply congrArg (relativeCoboundaries π s n).mkQ
  exact cocycles_ext s n fun y => he (z.val y)

theorem onCohomology_comp_lift {I : Type*} [LieRing I] [LieAlgebra ℂ I]
    {d : I →ₗ⁅ℂ⁆ Module.End ℂ M} (hd : ∀ Y X m, π Y (d X m) = d X (π Y m))
    {a : UniversalEnvelopingAlgebra ℂ I} (he : ∀ m, S (P m) = lift ℂ d a m)
    (x : relativeLieAlgebraCohomology π s n) :
    onCohomology s n S hS (onCohomology s n P hP x) = lift ℂ (inducedLie n s d hd) a x := by
  obtain ⟨z, rfl⟩ := (relativeCoboundaries π s n).mkQ_surjective x
  obtain ⟨w, hw, hw'⟩ := inducedLie_lift_mkQ s n hd a z
  rw [hw, onCohomology_mkQ, onCohomology_mkQ]
  apply congrArg (relativeCoboundaries π s n).mkQ
  exact cocycles_ext s n fun y => (he (z.val y)).trans (hw' y).symm

end Composition
theorem isIntertwiner_mapSpace :
    (gkModule ρ t q).IsIntertwiner (gkModule σ t q) (mapSpace t q T hT) := by
  constructor
  · intro k x
    exact onCohomology_commute t q (diagonal_mapFunctions T hT)
      (B := rightAction R V k) (C := rightAction R W k)
      (fun X => diagonal_rightAction ρ X k) (fun X => diagonal_rightAction σ X k)
      (fun _ => functions_ext fun _ => rfl) x
  · intro X x
    exact onCohomology_commute t q (diagonal_mapFunctions T hT)
      (B := twisted ρ X) (C := twisted σ X)
      (fun Y => diagonal_twisted ρ Y X) (fun Y => diagonal_twisted σ Y X)
      (fun f => functions_ext fun k => hT (R.pairAdjoint k X) (f.val k)) x

/-- Central splittings of the coefficient module descend to all degrees of
Zuckerman cohomology. The induced maps intertwine both actions. -/
theorem hasCentralSplitting_gkModule (hI : R.IsInnerType)
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (h : HasCentralLieSplitting ρ σ χ) :
    (gkModule ρ t q).HasCentralSplitting (gkModule σ t q) χ := by
  obtain ⟨p, s, e, he, hp, hs, hps, hsp⟩ := h
  refine ⟨mapSpace t q p hp, mapSpace t q s hs, e, he, isIntertwiner_mapSpace t q p hp,
    isIntertwiner_mapSpace t q s hs, ?_, ?_⟩
  · exact onCohomology_leftInverse t q (diagonal_mapFunctions s hs) (diagonal_mapFunctions p hp)
      (fun f => functions_ext fun k => hps (f.val k))
  · refine onCohomology_comp_lift t q (diagonal_mapFunctions p hp) (diagonal_mapFunctions s hs)
      (diagonal_twisted ρ) (a := e.val) ?_
    intro f
    apply functions_ext
    intro k
    rw [twisted_lift_apply, innerTypeEnvelopingCenter A G R hI (k : G) e.val e.property]
    exact hsp (f.val k)

end Zuckerman
end Langlands.RealReductive
