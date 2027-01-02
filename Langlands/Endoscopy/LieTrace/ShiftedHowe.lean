import Langlands.Endoscopy.LieTrace.LimitHowe
import Langlands.Endoscopy.LieTrace.EquisingularHowe
import Langlands.Endoscopy.LieTrace.GenericLieShift

/-! # Howe finiteness through central shifts -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel MeasureTheory SimultaneousTransfer LieParabolic Filter _root_.Topology
open Langlands.TraceFormula.Local GMFamily Classical
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
  (C : LeviCoordinates (Iso.refl G) (Iso.refl M)) {I : Type v} (X : I → Space M)
  (B : Set (Space M))

/-- Restrict the perturbations to a common neighborhood and require both centralizer identities. -/
def GoodShift (i : I) (z : splitCenterLie M) : Prop :=
  z.val ∈ B ∧ torus G (incl C (X i + z.val)) = (torus M (X i)).map C.chart.i ∧
    LinearMap.ker (LieAlgebra.ad F _ (incl C (X i + z.val))) =
      (LinearMap.ker (LieAlgebra.ad F _ (X i))).map (incl C)

/-- A single index type for all the perturbed points. -/
abbrev ShiftIndex := {k : I × splitCenterLie M // GoodShift C X B k.1 k.2}

/-- Approach zero through good shifts of the specified point. -/
def shiftFilter (i : I) : Filter (ShiftIndex C X B) :=
  (𝓝 (0 : splitCenterLie M)).comap (fun k => k.val.2) ⊓ 𝓟 {k | k.val.1 = i}

/-- The perturbed point in the initial Levi. -/
def shifted (k : ShiftIndex C X B) : Space M := X k.val.1 + k.val.2.val
end

/-- The chosen family of integrals occurs in a compatible system closed under proper
faces. Stabilizer containment at the distinguished member is checked separately. -/
inductive InFaceSystem {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : Submodule ℝ E} {K : Type v} (Y : K → Space H) :
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {R : Finset E},
      ArthurHeights (Iso.refl G) (Iso.refl H) R a → ∀ (Z : K → Space G) {dg : Ambient G},
      (∀ k, OrbitMeasure dg.val (torus G (Z k))) → Prop where
  | member {Λ : Type t} (R : Λ → Finset E)
      (G : Λ → GroupScheme (Spec (CommRingCat.of F)))
      [∀ j, IsAffineHom (G j).X.hom] [∀ j, LocallyOfFiniteType (G j).X.hom]
      (A : ∀ j, ArthurHeights (Iso.refl (G j)) (Iso.refl H) (R j) a)
      (origin : ∀ j, ((A j).parabolic (A j).base).z = 1)
      (jordan : ∀ j p, Nonempty ((A j).Jordan p))
      {dg : ∀ j, Ambient (G j)}
      (m : ∀ j k, OrbitMeasure (dg j).val (torus (G j) (leviPoint (A j) (Y k))))
      (j₀ : Λ)
      (stab : ∀ j, j ≠ j₀ → ∀ k, StabilizerInLevi (A j) (leviPoint (A j) (Y k)))
      (faces : ∀ j (q : ProperFace (R j) a), ∃ (r : Λ)
        (C : LeviCoordinates (Iso.refl (G j)) (Iso.refl (G r))) (h : R r = leviRoots (R j) q.val),
        (∃ p, RefinesFace (A j) q.val C (atRoots (A r) h) p) ∧
        ∀ k, CompatibleEquisingularOrbit C (leviPoint (A j) (Y k)) (leviPoint (A r) (Y k))
          (m j k) (m r k)) :
      InFaceSystem Y (A j₀) (fun k => leviPoint (A j₀) (Y k)) (m j₀)

/-- Support, linearity and Howe finiteness for limits of weighted sums of the
shifted integrals, assuming pointwise convergence of the sum. -/
def ShiftedHoweStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (C : LeviCoordinates (Iso.refl G) (Iso.refl M)) {I : Type v} (X : I → Space M)
    (B : Set (Space M)), IsCompact B → B ∈ 𝓝 (0 : Space M) →
    (∃ P : Set (Space M), IsCompact P ∧ ∀ i, ∃ y ∈ P, ∃ g : rationalPoints M, X i = g • y) →
    (∀ i, (shiftFilter C X B i).NeBot) ∧
    ∀ {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Finset E} {J : Type w} [Fintype J] (a : J → Submodule ℝ E)
      (H : J → GroupScheme (Spec (CommRingCat.of F)))
      [∀ j, IsAffineHom (H j).X.hom] [∀ j, LocallyOfFiniteType (H j).X.hom]
      (e : ∀ j, M ⟶ H j) (A : ∀ j, ArthurHeights (Iso.refl G) (Iso.refl (H j)) R (a j)),
      (∀ j, e j ≫ ((A j).parabolic (A j).base).levi ≫ ((A j).parabolic (A j).base).incl =
        C.levi ≫ C.incl) →
      let Z := fun k => incl C (shifted C X B k)
      ∀ {dg : Ambient G} (m : ∀ k, OrbitMeasure dg.val (torus G (Z k))),
      (∀ j, InFaceSystem.{u,max u v,w,t}
        (fun k => Lie.targetMapLinear (e j) F (shifted C X B k)) (A j) Z m) →
      ∀ c : ShiftIndex C X B → J → ℂ,
      let S := fun f k => ∑ j, c k j * equisingularLieJ (A j) (Z k) (m k) f
      (∀ i f, ∃ r, Tendsto (S f) (shiftFilter C X B i) (𝓝 r)) →
      (∀ j k f, Integrable (equisingularDensity (A j) (Z k) f) (m k).ν) ∧
      ∃ D : I → Module.Dual ℂ (SchwartzBruhat (Space G)),
        (∀ i f, Tendsto (S f) (shiftFilter C X B i) (𝓝 (D i f))) ∧
        OrbitNeighborhoodSupport (rationalPoints G) (fun i => incl C (X i)) D ∧ HoweFinite D

end Langlands.Endoscopy.LieTrace
