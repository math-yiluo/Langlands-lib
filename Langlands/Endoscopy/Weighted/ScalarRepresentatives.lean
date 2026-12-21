import Langlands.Endoscopy.Weighted.ScalarUnits
import Langlands.Endoscopy.Weighted.LocalOrbitIndependenceProof
import Langlands.GroupScheme.Rational.RootKernelIdentityWeights

/-! # Changing representatives in the scalar extension formula -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory
open GroupScheme.GaloisPointComparison Nonstandard
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie RationalLie

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

namespace LeviExtension

variable {G M : GroupScheme (Spec (CommRingCat.of F))}
    {G' M' : GroupScheme (Spec (CommRingCat.of K))} {i : M ⟶ G} {j : M' ⟶ G'}
    [IsAffineHom M.X.hom] [IsAffineHom M'.X.hom] (E : LeviExtension i j)

/-- Scalar extension in the Lie algebra of the Levi. -/
def leviLie : RationalLie.Space M →+ RationalLie.Space M' :=
  (Lie.targetMapLinear E.levi.hom K).toAddMonoidHom.comp
    (Lie.kernelFieldExtension (K := K) M).toAdditive

/-- The square of embeddings defining the scalar extension also commutes
on Lie vectors. -/
theorem lie_inclusion [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] (y : RationalLie.Space M) :
    E.lie (Lie.targetMapLinear i F y) = Lie.targetMapLinear j K (E.leviLie y) := by
  let z := Additive.ofMul (Lie.kernelFieldExtension (K := K) M y.toMul)
  have h : Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMapLinear i F y).toMul) =
      Lie.targetMapLinear ((GroupScheme.baseChange (baseMap F K)).map i) K z :=
    congrArg Additive.ofMul (Lie.kernelFieldExtension_target (K := K) i y.toMul)
  change Lie.targetMapLinear E.ambient.hom K
      (Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMapLinear i F y).toMul)) =
    Lie.targetMapLinear j K (Lie.targetMapLinear E.levi.hom K z)
  rw [h, ← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, E.square,
    Lie.targetMapLinear_comp, LinearMap.comp_apply]

end LeviExtension

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The rational representative in the Levi before applying the differential
of the embedding into the ambient group. -/
def LocalLieFamily.leviPoint (U : LocalLieFamily C e) (a : RegularParameter π ρ S)
    (c : LeviClasses (U.y a)) : RationalLie.Space C.M :=
  GeometricLie.endpoint (SeparableClosure F) C.M (U.y a) ((U.orbit a).A.repr c)

attribute [local instance] relativeMeasurable relativeBorel

/-- Left multiplication by a Levi element translates the vertices without
changing the hull volume. -/
theorem LocalLieFamily.weight_levi_mul (U : LocalLieFamily C e) (a : RegularParameter π ρ S)
    (c : LeviClasses (U.y a)) (n : rationalPoints C.M) (g : rationalPoints C.G) :
    arthurWeight (U.family.data a).μ
        ((U.family.data a).Y c (Quotient.mk _ (rationalPoints.map C.i n * g))) =
      arthurWeight (U.family.data a).μ ((U.family.data a).Y c (Quotient.mk _ g)) :=
  (U.orbit a).weight_change C.parabolics C.parabolics (LeviHeight.project C.P C.L ρ e U.height)
    volume (U.orbit a) n c g

namespace TorusAlignment

variable {E : LeviExtension C.i C'.i} (A : TorusAlignment C C' E)
    (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)
    (a : RegularParameter π ρ S) (a' : RegularParameter π' ρ S)
    (c : LeviClasses (U.y a)) (c' : LeviClasses (U'.y a')) (n : rationalPoints C'.M)

/-- A rational conjugacy in the upper Levi induces the corresponding ambient conjugacy. -/
theorem point_conjugate (hp : U'.leviPoint a' c' = n • E.leviLie (U.leviPoint a c)) :
    (show RationalLie.Space C'.G from (U'.family.data a').point c') =
      rationalPoints.map C'.i n • E.lie ((U.family.data a).point c) := by
  change Lie.targetMapLinear C'.i K (U'.leviPoint a' c') =
    rationalPoints.map C'.i n • E.lie (Lie.targetMapLinear C.i F (U.leviPoint a c))
  rw [hp, E.lie_inclusion, GeometricLie.target_smul]

variable [Algebra ↥𝒪[F] ↥𝒪[K]] [Algebra ↥𝒪[F] K]
    [IsScalarTower ↥𝒪[F] ↥𝒪[K] K] [IsScalarTower ↥𝒪[F] F K]
    (hOrd : ∀ x : F, FML.ord K (algebraMap F K x) = FML.ord F x)
    (d : (C.B.baseChange ↥𝒪[K] K).Iso C'.B E.ambient)

include A hOrd d in
/-- If the upper representative is conjugated by `n`, use the same element
to translate the image coset. -/
theorem weightedUnit_conjugate
    (hp : (show RationalLie.Space C'.G from (U'.family.data a').point c') =
      rationalPoints.map C'.i n • E.lie ((U.family.data a).point c)) (g : rationalPoints C.G) :
    (U'.family.data a').weightedUnit c' (Quotient.mk _ (rationalPoints.map C'.i n * E.point g)) =
      (U.family.data a).weightedUnit c (Quotient.mk _ g) := by
  unfold LieSumData.weightedUnit
  refine congrArg₂ (· * ·) ((U'.weight_levi_mul a' c' n (E.point g)).trans
    (A.weight_eq U U' hOrd (fun x => (E.point_integral_iff hOrd d x).mpr) a a' c c' g)) ?_
  let y : RationalLie.Space C.G := (U.family.data a).point c
  let y' : RationalLie.Space C'.G := (U'.family.data a').point c'
  change y' = rationalPoints.map C'.i n • E.lie y at hp
  change (RationalLie.lattice C'.B).indicator (fun _ => (1 : ℝ))
      ((rationalPoints.map C'.i n * E.point g)⁻¹ • y') =
    (RationalLie.lattice C.B).indicator (fun _ => (1 : ℝ)) (g⁻¹ • y)
  classical
  rw [hp, mul_inv_rev, mul_smul, inv_smul_smul, ← map_inv, ← E.lie_smul,
    Set.indicator_apply, Set.indicator_apply, E.lie_lattice_iff hOrd d]

end TorusAlignment
end Langlands.Endoscopy.Weighted
