import Langlands.Stabilization.Spectral.SharpEndoscopic
import Langlands.Stabilization.Spectral.SharpDiscrete
import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition

/-! # Sharp decomposition and insertion for the endoscopic sum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete AdelicTwist.Stability

universe v w v' w' u t z

namespace Sharp

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {A : GlobalAction.{t} D} {M : Type z} [AddCommGroup M] [Module ℂ M]
  {T : TraceAction A M}

/-- Local characters and transfer through the corresponding components for the
stable terms at `ν`. The trace comparison is required only at levels containing
all ramified places of the datum. -/
structure Family (B : TensorSystem T (places ram)) (E : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) where
  data : ∀ j : E.J, EndoscopicCharacter B (places (ram ∪ E.r j))
  form : E.J → M →ₗ[ℂ] ℂ
  factors : ∀ j, (data j).FactorsThrough (form j)
  compares : ∀ V, ram ⊆ V → ∀ j ∈ E.E V, ∀ (f : A.Factors (places V)) (g : D.Test),
    Represents K V f g → form j (B.tensor (places V) f) = S.traceAt (E.source j).rows.total ν g

variable {B : TensorSystem T (places ram)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
  {ν : CanonicalInfinitesimalCharacter F G D.smooth}

/-- The weighted sum over the data unramified off the displayed level. -/
def Family.value (H : Family B E ν) (V : Finset (FinitePlace F)) (f : A.Factors (places V)) : ℂ :=
  ∑ j ∈ E.E V, E.weight j * H.form j (B.tensor (places V) f)

end Sharp

open Sharp

/-- MW X.8.1(7) and (8) at a fixed infinitesimal character. -/
def SharpFamilyStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] {D : AdelicTwist F G}
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} {A : GlobalAction.{t} D}
    {M : Type z} [AddCommGroup M] [Module ℂ M] {T : TraceAction A M}
    {B : TensorSystem T (places ram)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} (H : Family B E ν)
    (N : AdelicSpectralNorms D), E.Inputs N →
    ∀ {V U : Finset (FinitePlace F)}, ram ⊆ V → V ⊆ U → A.Large (places V) →
    ∀ f : A.Factors (places V),
    (∀ g, Represents K V f g → H.value V f = S.traceAt E.coefficients ν g) ∧
    Finite (A.C (places V)) ∧
    (∀ χ : A.C (places V), H.value V (B.globalProject χ f) =
      ∑ j ∈ E.E V, if (H.data j).character.val = χ.val then
        E.weight j * H.form j (B.tensor (places V) f) else 0) ∧
    (∀ χ : A.C (places V), H.value V (B.globalProject χ f) =
      H.value U (B.globalProject χ (GlobalAction.enlarge B.unit (places U) f))) ∧
    H.value V f = ∑' χ : A.C (places V), H.value V (B.globalProject χ f)

end Langlands.Stabilization.Spectral

#check Langlands.Stabilization.Spectral.SharpFamilyStatement
