import Langlands.Stabilization.Global.HeckeBlocks
import Langlands.Stabilization.Global.HeckeSplit

/-! # Spectral support on the ambient twisted linear group -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.GroupScheme
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.NormOneLeviInduction
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral

universe u v w
variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}

namespace HeckeLevi
variable [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {κ : Type w} (H : HeckeLevi Z V κ)
  [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]

/-- The infinitesimal character dictionary between the ambient realization
and the general linear group over `K`, on the terms of the trace formula.
The two norm conventions are compared only on occurring characters. -/
def GLLabels (P : HeckeParameter Z K A N) (M : AutomorphicModel Z.D)
    {S : Finset (FinitePlace F)} (J : HeckeJoint Z S) : Prop :=
  ∃ ident : CanonicalInfinitesimalCharacter F Z.G J.twist.smooth ≃ (EnvelopingCenter K N →ₐ[ℂ] ℂ),
    ∀ (f : Z.Level S) (a : J.pairs), H.joint J f a ≠ 0 →
      (J.family a).val ∈ Z.U.CAutAt M S ∧
      (∀ wt, IsHighestWeightCharacter K N wt (ident a.val.1) →
        J.radius a = imaginaryInfinitesimalNorm K N wt) ∧
      ∀ ψ, P.c ψ = classOf (J.family a) →
        IsHighestWeightCharacter K N (P.weight ψ) (ident a.val.1)

end HeckeLevi

/-- Every nonzero component on the twisted side has both labels of the same
parameter. The finite and infinitesimal assertions are needed together. -/
def HeckeAmbientStatement : Prop :=
  FixedRadiusStatement.{v,0,w} → HeckeJointStatement.{v,0,w,0} → HeckeLevelsStatement →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} [IsAffineHom Z.G.X.hom]
    [LocallyOfFiniteType Z.G.X.hom] (P : HeckeParameter Z K A N) (M : AutomorphicModel Z.D)
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {κ : Type w} (H : HeckeLevi Z V κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (t : ℝ) (I : Z.D.space →ₗ[ℂ] ℂ) (U : Z.U.LevelParts Z.D) (C : Z.U.ClassParts Z.D),
    P.Classifies M → ExpandsAt Z.V I U → Expands Z.V I U C →
    (∀ S, Z.V ⊆ S → ∃ J : HeckeJoint Z S, H.AtRadius J t I ∧ H.GLLabels P M J) →
    AutomorphicAt Z.V M U ∧
    (∀ S, Z.V ⊆ S → ∀ f : Z.Level S, ∀ b ∈ (U S f).support,
      ∃! ψ, P.t ψ = t ∧ P.c ψ = classOf b) ∧
    (∀ f : Z.D.space, ∀ c ∈ (C f).support, ∃! ψ, P.t ψ = t ∧ P.c ψ = c) ∧
    (∀ c, ¬ P.Occurs t c → Z.component id C c = 0)

end Langlands.Stabilization.Global
