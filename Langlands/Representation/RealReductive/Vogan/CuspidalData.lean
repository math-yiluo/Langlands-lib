import Langlands.Representation.RealReductive.HarishChandraModule
import Langlands.Representation.RealReductive.Vogan.ThetaStableData
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # The cuspidal data of a Vogan character

The zero Levi of the parabolic pair contains the compact Cartan factor. Its
discrete series module is specified by the compact Cartan instance of
determinant-twisted cohomological induction.
-/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.RealReductive

open Langlands.Archimedean HarishChandraPair MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A pair module is a model of the smooth `K`-finite vectors with their natural actions. -/
def RealReductiveGroup.IsHarishChandraModel (R : RealReductiveGroup 𝔸 G)
    (π : FrechetRepresentation.{v, w} G) (X : ModuleRep.{v, u, w'} R.harishChandraPair) : Prop :=
  ∃ (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π))
    (h : IsHarishChandraModuleOf R π ρ dπ),
    X.IsEquivalent { Space := harishChandraSpace R π, groupAction := ρ, lieAction := dπ
                     isGKModule := h.2.2 }

/-- A realization of the zero Levi has its prescribed Lie algebra inside the real matrix algebra. -/
def ParabolicPair.IsZeroLeviRealization (P : ParabolicPair R)
    (M : RealReductiveSubgroup R P.zeroLeviSubgroup) : Prop :=
  M.group.lieAlgebra = P.zeroLeviLieAlgebra.map R.lieAlgebra.incl

/-- The compact Cartan standard module. The θ-stable Borel has Levi the compact
Cartan, and its one-dimensional input is the character with the noncompact
nilradical determinant removed. -/
def VoganThetaParabolic.IsCompactCartanInduction (Q : VoganThetaParabolic R)
    (C : VoganCartan R) (weight : Module.Dual ℂ C.complexLie)
    (τ : C.compactSubgroup →* ℂˣ) (X : ModuleRep.{v, u, w} R.harishChandraPair) : Prop :=
  C.lie.toSubmodule ≤ R.realKAlgebra.toSubmodule ∧
  Q.HasRootGeometry C weight ∧
  LinearMap.range Q.levi.complexInclusion.toLinearMap = C.complexLie ∧
  R.complexLieNormalizer Q.lie = C.compactSubgroup ∧
  (∀ α, C.IsRoot α → ∀ H, C.IsCoroot α H → (C.compactWeight weight H).re ≠ 0) ∧
  ∃ (δ : C.compactSubgroup →* ℂˣ)
    (W : ModuleRep.{v, u, max u v w} Q.levi.group.harishChandraPair)
    (e : W.Space ≃ₗ[ℂ] ℂ),
    Q.HasCompactCharacter C weight τ δ ∧
    (∀ (k : Q.levi.group.maximalCompact) (t : C.compactSubgroup),
      (k.1 : G) = (t : G) → ∀ x, e (W.groupAction k x) = (δ t : ℂ) * e x) ∧
    (∀ (Y : Q.levi.group.complexLieAlgebra) (H : C.complexLie),
      Q.levi.complexInclusion Y = (H : R.complexLieAlgebra) →
        ∀ x, e (W.lieAction Y x) = (weight - C.rhoParabolic weight) H * e x) ∧
    Q.IsStandardInduction W X

namespace VoganCharacterData

variable (γ : VoganCharacterData R)

/-- The compact Cartan in a subgroup realizes the compact factor of the original
Cartan. The weight and character are pulled back by the actual inclusions. -/
def IsCompactFactorStandardModule {S : Subgroup G} (M : RealReductiveSubgroup R S)
    (X : ModuleRep.{v, u, w} M.group.harishChandraPair) : Prop :=
  ∃ (C : VoganCartan M.group) (j : C.complexLie →ₗ[ℂ] γ.cartan.complexLie)
    (τ : C.compactSubgroup →* ℂˣ) (Q : VoganThetaParabolic M.group),
    C.lie.toSubmodule.map M.lieInclusion.toLinearMap = γ.cartan.compactLie ∧
    C.compactSubgroup.map S.subtype = γ.cartan.compactSubgroup ∧
    (∀ H, (j H : R.complexLieAlgebra) = M.complexInclusion H) ∧
    (∀ (t : C.compactSubgroup) (t' : γ.cartan.compactSubgroup),
      (t.1 : G) = (t' : G) → τ t = γ.compactCharacter t') ∧
    Q.IsCompactCartanInduction C (γ.weight.comp j) τ X

/-- The attached cuspidal data `(MA, δ, ν)`. The zero-Levi representation is
irreducible, unitary and square integrable on `M`, and its Harish-Chandra
module is `X_M(γ|_T)`. -/
def HasCuspidalData (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) : Prop :=
  γ.HasSplitExponent P.splitPart ν ∧
  P.splitSubgroup = γ.cartan.splitSubgroup ∧
  P.leviSubgroup = Subgroup.centralizer (γ.cartan.splitSubgroup : Set G) ∧
  δ.IsIrreducible ∧ δ.IsUnitary ∧
  (letI : MeasurableSpace P.zeroLeviSubgroup := borel _
   ∃ μ : Measure P.zeroLeviSubgroup, μ.IsHaarMeasure ∧
     ∀ x y, MemLp (fun m => ⟪δ.action m x, y⟫_ℂ) 2 μ) ∧
  ∃ (M : RealReductiveSubgroup R P.zeroLeviSubgroup)
    (X : ModuleRep.{v, u, max u v w} M.group.harishChandraPair),
    P.IsZeroLeviRealization M ∧
    M.group.IsHarishChandraModel δ.toFrechet X ∧
    γ.IsCompactFactorStandardModule M X

end VoganCharacterData

end Langlands.RealReductive
