import Langlands.Stabilization.Global.HeckeInduction

/-! # Removal of proper Levi terms at an elliptic Hecke parameter -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification

universe u v w

/-- At the class and radius of an elliptic parameter, lower-degree support
and the standard direct-sum identities exclude the proper inducing spaces.
Consequently the weighted proper remainder vanishes on every level test. -/
def LateProperLeviStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (ψ : LinearParameters A N),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    ¬ P.LeviSource R (P.t ψ) (P.c ψ) ∧
    ∀ {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
      {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] {κ : Type w} (H : HeckeLevi X V κ)
      [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
      {S : Finset (FinitePlace F)} (J : HeckeJoint X S)
      (q : ↥(X.U.CA X.D) → Z.U.CA Z.D),
      H.Sources P R J q (P.t ψ) (P.c ψ) →
      let T := J.fibre (q ∘ classOf) (P.t ψ) (P.c ψ)
      H.EmptyProper J T ∧ ∀ f : X.Level S, H.remainder J T f = 0

end Langlands.Endoscopy.Classification
