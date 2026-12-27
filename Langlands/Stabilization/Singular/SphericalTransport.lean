import Langlands.Stabilization.Singular.CentralizerSign
import Langlands.BruhatTits.Cartan.HyperspecialModelTorusCartanStatement
import Langlands.TraceFormula.Local.UntwistedSpecialization
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Transport of spherical orbital integrals under rational automorphisms -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme Geometric.Descent Langlands.AlgebraicGeometry.PointTopology
set_option autoImplicit false

/-- Transport between full centralizers and their quotient integrals for the
change of representative from `x` to `y` by `α` and rational conjugacy. -/
def OrbitalChangeOfVariables {P : Type*} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (α : P →* P) (x y r : P) (f : P → ℂ) : Prop :=
  let I := Subgroup.centralizer ({x} : Set P)
  let J := Subgroup.centralizer ({y} : Set P)
  ∃ u : I ≃ₜ* J, (∀ b : I, (u b).val = r * α b.val * r⁻¹) ∧
    ∀ [MeasurableSpace P] [BorelSpace P] [MeasurableSpace I] [BorelSpace I]
      [MeasurableSpace J] [BorelSpace J]
      [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
      [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
      (dg : Measure P) [dg.IsHaarMeasure] [dg.Regular] [dg.IsMulRightInvariant]
      (di : Measure I) [di.IsHaarMeasure] [di.Regular] [di.IsMulRightInvariant]
      (dj : Measure J) [dj.IsHaarMeasure] [dj.Regular] [dj.IsMulRightInvariant]
      (ν₁ : Measure (LeftQuotient I)) (ν₂ : Measure (LeftQuotient J)),
      IsCompatible I dg di ν₁ → IsCompatible J dg dj ν₂ → di.map u = dj →
        (∫ q, Local.conjugationOrbit y (H := J) le_rfl f q ∂ν₂) =
          ∫ q, Local.conjugationOrbit x (H := I) le_rfl f q ∂ν₁

/-- An automorphism preserving the hyperspecial subgroup and fixing the
model split torus preserves spherical tests, signs and orbital integrals
with transported centralizer measures. -/
def SphericalTransportStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))), IsSplitTorus S.toGrp →
    ∀ (j : S.toGrp ⟶ M.group), IsClosedSubgroup j →
    IsMaximalSplitTorus
      (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map j) →
    IsMaximalSplitTorus (M.genericTorusMap S j) →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    letI : Smooth G.X.hom := hG.smooth
    letI : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
    ∀ (a : G ≅ G),
    let α := rationalPoints.map a.hom
    let K := M.integralPoints
    (∀ g, α g ∈ K ↔ g ∈ K) →
    (∀ s, α (rationalPoints.map (M.genericTorusMap S j) s) =
      rationalPoints.map (M.genericTorusMap S j) s) →
    ∀ f : rationalPoints G → ℂ, (∀ k ∈ K, ∀ l ∈ K, ∀ g, f (k * g * l) = f g) →
    (∀ g, f (α g) = f g) ∧
    ∀ x : rationalPoints G, IsConnectedReductive (fullCentralizer hG x).group →
    ∀ r y : rationalPoints G, y = r * α x * r⁻¹ →
      IsConnectedReductive (fullCentralizer hG y).group ∧
      centralizerSign hG y = centralizerSign hG x ∧ OrbitalChangeOfVariables α x y r f

end Langlands.Stabilization.Singular
