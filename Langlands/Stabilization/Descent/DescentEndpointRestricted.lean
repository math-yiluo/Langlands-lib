import Langlands.Stabilization.Descent.DescentEndpointFibre
import Langlands.Stabilization.Descent.DescentSupported

/-! # Triangular comparison on one occurrence and its inner terms -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters
open StableParameters DescentRefinement DescentCorrection DescentComparison DescentMarking
open DescentTriangular DescentReciprocal
open scoped Classical

universe u v w z s

namespace DescentEndpoint

/-- The selected occurrence and the family closed under taking its inner children. -/
def Needed {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    (S : System.{u} F V) (i k : S.I) : Prop :=
  k = i ∨ (S.input k).X.QuasiSplitInner

/-- Compare rows only after the four support tests and exceptional exclusion. -/
def OnLocus {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} (P : S.Parameters) (R : P.Places) (D : P.Centralizers)
    (L : P.SplitModels D) (K : P.Characters) (i : S.I) : Prop :=
  ∀ k, Needed S i k → ∀ x, P.DescentLocus R D L K k x → x ∉ (P.data k).exceptional →
  ∃ H : ∀ j, Chambers (P.data j).source,
    let E : Expansion.{u} F V := ⟨S, P, R, D, k, H⟩
    ∃ T : E.Torus, Compared.{u,v,w,z,s} E T x

/-- The support, parameter-place and chamber comparison inputs. -/
def RestrictedInputs : Prop :=
  TransferSupportStatement.{u} ∧ LevelComparisonStatement.{u} ∧
  EllipticSupportStatement.{u} ∧ DiagramCharacterStatement.{u} ∧ DescentCasesStatement.{u} ∧
  DescentSupportedStatement.{u} ∧ ParameterPlacesStatement.{u} ∧
  FibreInputs.{u,v,w,z,s} ∧ DescentEndpointFibreStatement.{u,v,w,z,s}

end DescentEndpoint

open DescentEndpoint

/-- Recover the invariant coefficient on the good nonexceptional locus
without requiring comparison data at unrelated non-inner occurrences. -/
def DescentEndpointRestrictedStatement : Prop :=
  RestrictedInputs.{u,v,w,z,s} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {S : System.{u} F V}
    (P : S.Parameters) (R : P.Places) (D : P.Centralizers) (L : P.SplitModels D)
    (K : P.Characters) (i : S.I), P.RootComparison R → InnerExclusion (S := S) →
    P.SupportData R D L K → OnLocus.{u,v,w,z,s} P R D L K i →
    (∀ j : S.Inner, ∀ x, (R j.val).Good x → P.SA j x = value P R D j x) ∧
    ∀ k, Needed S i k → ∀ x, (R k).Good x →
      P.AE k x = DescentReciprocal.expansion P R D k x ∧
      (¬ P.DescentLocus R D L K k x → P.AE k x = 0) ∧
      (x ∉ (P.data k).exceptional → P.AE k x = (P.data k).invariant x)

end Langlands.Stabilization.Descent
