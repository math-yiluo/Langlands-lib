import Langlands.Endoscopy.Generic.CartanCover
import Langlands.Endoscopy.Generic.WeylRows

/-! # Ordinary Weyl sums from measured Cartan charts and finite fibre identities -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace MeasureTheory WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u o
namespace WeylRows

variable {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    {ψ : UnitaryAdditiveCharacter F} {Ω : Type o} [MeasurableSpace Ω]
    (P : Kernel G ψ) (C : Cartans G) (m : Measure Ω)

/-- The reference measures of the Cartan charts are the self-dual ones. -/
abbrev Charts := CartanCover (fun i => P.dZ (C.point i)) m

/-- The normalized integrals are bounded on each regular Cartan. -/
def CartanBound : Prop := ∀ f i, ∃ M : ℝ, ∀ z : Cartan G (C.point i),
  Regular G z.val → ‖P.J z.val f‖ ≤ M

/-- On a compact part of a Cartan, the associated stable parameters have
representatives in a compact set of the target Lie algebra. -/
def BoundedCharts (K : Type u) [Field K] [Algebra F K] (p : Ω → Space H)
    (A : Charts P C m) : Prop :=
  ∀ i j, ∀ S : Set (Cartan G (C.point i)), IsCompact S → ∃ T : Set (Space H), IsCompact T ∧
    ∀ x ∈ (A.chart i j).region, x ∈ S → ∃ y ∈ T, Regular H y ∧
      y ∈ LieKernel.stable H K (p ((A.chart i j).param x))

/-- Finite weighted multiplicities of rational orbits above a parameter,
expressed against arbitrary invariant functions without integration. -/
def CountsOrbits {I : Type u} (p : Ω → I) (X : OrbitalRows G I) (A : Charts P C m) : Prop :=
  ∀ f : Space G → ℂ, (∀ (g : rationalPoints G) x, f (g • x) = f x) → ∀ᵐ w ∂m,
    A.push (fun i => (weylOrder G (C.point i) : ℂ)⁻¹) (fun _ z => f z.val) w =
      ∑ j, X.weight (p w) j * f (X.point (p w) j)

/-- Weight of the reverse fibre before multiplying by an orbital integral. -/
def reverseWeight {D : OrdinaryData G H} {x : Space G} (R : Reverse K D x)
    (b : Space H → ℂ) : ℂ :=
  ∑ j : Fin R.Z.n, ((R.classes j).n : ℂ)⁻¹ * D.Δ (R.Z.point j) x * b (R.Z.point j)

end WeylRows

set_option maxHeartbeats 1200000 in
/-- The two finite counts on the Cartan and parameter sides, with compact
control of the charts, suffice for reindexing the ordinary Weyl sums. -/
def CartanDisintegrationStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (D : OrdinaryData G H) {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ)
    (C : Cartans G) (E : Cartans H) (V : ∀ x, Regular G x → Reverse K D x)
    {Ω : Type o} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (m : Measure Ω) (p : Ω → OrdinaryRow K D) (A : Charts P C m) (B : Charts Q E m),
    P.IsKernel → Q.IsKernel → CartanBound P C → CartanBound Q E →
    (∀ w, Regular H (p w).y) → Continuous (fun w => (p w).y) →
    BoundedCharts P C m K (fun w => (p w).y) A → BoundedCharts Q E m K (fun w => (p w).y) B →
    CountsOrbits P C m p (ordinarySource K D) A → CountsOrbits Q E m p (ordinaryTarget K D) B →
    (∀ b : Space H → ℂ, (∀ x y, Regular H x → Regular H y → y ∈ LieKernel.stable H K x → b y = b x) →
      (∀ i, ∀ᵐ z : Cartan G (C.point i) ∂P.dZ (C.point i), ∀ hz : Regular G z.val,
        A.pull (fun w => b (p w).y) i z = reverseWeight (V z.val hz) b) ∧
      (∀ i, ∀ᵐ z : Cartan H (E.point i) ∂Q.dZ (E.point i),
        B.pull (fun w => b (p w).y) i z = b z.val)) →
    Disintegration P Q C E V m p

end Langlands.Endoscopy.Generic
