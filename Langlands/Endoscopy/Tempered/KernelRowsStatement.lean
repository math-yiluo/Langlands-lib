import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.Tempered.DiscriminantRayStatement

/-! # Regular Lie kernel rows as measured orbital distributions -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open MeasureTheory MulAction QuotientIntegration HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe r

namespace KernelRows

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (hp : LieTrace.Converges P)

/-- Include the square root of the absolute Lie discriminant in the coefficient
of the raw orbital integral. -/
def term (z : Space G) (hz : Regular G z) (a : ℂ) : OrbitTerm P.dg.val (Space G) where
  x := z
  weight := a * lieDiscriminantFactor F z
  space := _
  borel := inferInstance
  ν := (P.measures z hz).ν
  compatible := ⟨_, inferInstance, inferInstance, (P.measures z hz).dh,
    inferInstance, inferInstance, (P.measures z hz).compat⟩
  integrable := hp z hz

/-- Keep the order and all the weights of the given rational representatives. -/
def rows {I : Type r} (A : OrbitalRows G I) (h : ∀ i j, Regular G (A.point i j))
    (i : I) : OrbitRow P.dg.val (Space G) where
  count := A.n i
  term j := term P hp (A.point i j) (h i j) (A.weight i j)

end KernelRows

open KernelRows

/-- Row values are the kernel sums. Coherent torus measures give the same
quotient measure for equal stabilizers. Ordinary matching is precisely equality
of the resulting distributions on the two tests for every ordinary row. -/
def KernelRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (hp : LieTrace.Converges P),
    (∀ {I : Type r} (A : OrbitalRows G I) (h : ∀ i j, Regular G (A.point i j)) f i,
      (rows P hp A h i).value f = A.values P f i) ∧
    (CoherentMeasures G P.dg P.measures →
      ∀ x y (hx : Regular G x) (hy : Regular G y) (a b : ℂ),
      stabilizer (rationalPoints G) x = stabilizer (rationalPoints G) y →
      (term P hp x hx a).quotientMeasure = (term P hp y hy b).quotientMeasure) ∧
    ∀ {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
      [LocallyOfFiniteType H.X.hom] (K : Type) [Field K] [Algebra F K]
      (D : OrdinaryData G H) (Q : Kernel H ψ) (hq : LieTrace.Converges Q)
      (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
      (hY : ∀ i j, Regular H ((ordinaryTarget K D).point i j)) f g,
      OrdinaryMatches K D P Q f g ↔
        (∀ y ∈ D.rows, Nonempty (Orbits G {x | D.image y x}) ∧
          Nonempty (Orbits H (stable H K y))) ∧
        ∀ i : OrdinaryRow K D,
          (rows P hp (ordinarySource K D) hX i).value f =
          (rows Q hq (ordinaryTarget K D) hY i).value g

end Langlands.Endoscopy.Tempered
