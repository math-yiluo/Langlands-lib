import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Langlands.GroupScheme.IntegralModel.IwasawaCellDynamic
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality

/-! # Levi descent of the weighted Lie integral of the integral lattice -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory QuotientIntegration
open MulAction ActionOrbital
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie ENNReal

universe u i j k l

local instance descentPointTop {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : TopologicalSpace (GroupScheme.rationalPoints H) :=
  rationalPointTopology F H.X

local instance descentPointGroup {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] :
    IsTopologicalGroup (GroupScheme.rationalPoints H) :=
  rationalPoint_isTopologicalGroup F H

local instance descentPointMeasurable {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    MeasurableSpace (GroupScheme.rationalPoints H) := borel _

local instance descentPointBorel {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] : BorelSpace (GroupScheme.rationalPoints H) := ⟨rfl⟩

/-- Levi descent of the weighted Lie integral of the unit test of the integral Lie
lattice (Waldspurger 2009, §4.4, p. 146 after (4) to p. 147).

`F` has characteristic zero, `G` is connected reductive with a hyperspecial integral
model `M`, `χ` is a cocharacter of
the model, `L = Z_G(λ)` is the Levi of its generic cocharacter `λ`, and `e : 𝔩 → 𝔤` is the
differential of `L → G`. The element `x` of `𝔩` has nonzero discriminant in `𝔤`, the
centralizer of `e x` in `𝔤` lies in `e 𝔩`, the centralizer of `e x` in `G(F)` is closed and
is the image of the centralizer of `x` in `L(F)`. The Haar
measures `dg` on `G(F)` and `dl` on `L(F)` give mass one to `K = M(𝒪)` and to `L(F) ∩ K`;
the Haar measures on the two centralizers correspond, and `ν`, `νL` are compatible
quotient measures. The weight of `H l u k`, for `l ∈ L(F)`, `u` in the rational points of
the unipotent radical `U_G(λ)` and `k ∈ K`, is the Levi weight of `H_L l`. Then the
normalized weighted Lie integral on `G(F)` of the unit test of the integral Lie lattice
`𝔨` at `e x` equals the normalized weighted Lie integral on `L(F)` of the unit test of
`e⁻¹ 𝔨` at `x`. -/
def LeviDescentActualStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    GroupScheme.IsConnectedReductive G →
    ∀ (M : GroupScheme.IntegralModel ↥𝒪[F] F G),
    GroupScheme.IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    ∀ (χ : (GroupScheme.Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group)
      [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
      [LocallyOfFiniteType (M.cellLevi χ).X.hom]
      (x : RationalLie.Space (M.cellLevi χ)),
    lieDiscriminant F (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x) ≠ 0 →
    (∀ y : RationalLie.Space G, ⁅GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x, y⁆ = 0 →
      y ∈ LinearMap.range (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F :
        RationalLie.Space (M.cellLevi χ) →ₗ[F] RationalLie.Space G)) →
    IsClosed (stabilizer (GroupScheme.rationalPoints G)
      (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x) :
        Set (GroupScheme.rationalPoints G)) →
    ∀ (hstab : (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x).map
        (GroupScheme.rationalPoints.map (M.cellLeviHom χ)) =
        stabilizer (GroupScheme.rationalPoints G)
          (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x))
      (dg : Measure (GroupScheme.rationalPoints G)) [dg.IsHaarMeasure]
      (dl : Measure (GroupScheme.rationalPoints (M.cellLevi χ))) [dl.IsHaarMeasure],
    dg (M.integralPoints : Set (GroupScheme.rationalPoints G)) = 1 →
    dl (GroupScheme.rationalPoints.map (M.cellLeviHom χ) ⁻¹' M.integralPoints) = 1 →
    ∀ (dh : Measure (stabilizer (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)))
      [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
      (dhL : Measure (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x))
      [dhL.IsHaarMeasure] [dhL.IsMulRightInvariant],
      dh = dhL.map (fun h => ⟨GroupScheme.rationalPoints.map (M.cellLeviHom χ) h,
        hstab ▸ ⟨h, h.2, rfl⟩⟩) →
    ∀ [MeasurableSpace (LeftQuotient (stabilizer (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)))]
      [BorelSpace (LeftQuotient (stabilizer (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)))]
      [MeasurableSpace (LeftQuotient (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x))]
      [BorelSpace (LeftQuotient (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x))]
      (ν : Measure (LeftQuotient (stabilizer (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x))))
      (νL : Measure (LeftQuotient (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x))),
      IsCompatible _ dg dh ν → IsCompatible _ dl dhL νL →
    ∀ {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (dv : Measure V) [dv.IsAddHaarMeasure]
      {IL : Type k} [Finite IL] {VL : Type l} [NormedAddCommGroup VL] [NormedSpace ℝ VL]
      [FiniteDimensional ℝ VL] [MeasurableSpace VL] [BorelSpace VL]
      (dvL : Measure VL) [dvL.IsAddHaarMeasure]
      (Y : LeftQuotient (stabilizer (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)) → I → V)
      (YL : LeftQuotient (stabilizer (GroupScheme.rationalPoints (M.cellLevi χ)) x) → IL → VL),
      (∀ (m : GroupScheme.rationalPoints (M.cellLevi χ))
        (t : GroupScheme.IntegralModel.subgroupFunctorPoints
          (GroupScheme.Dynamic.unipotent (M.genericCocharacter χ)))
        (c : M.integralPoints),
        arthurWeight dv (Y (Quotient.mk _ (GroupScheme.rationalPoints.map (M.cellLeviHom χ) m *
          ((t : GroupScheme.rationalPoints G) * c)))) =
        arthurWeight dvL (YL (Quotient.mk _ m))) →
      Measurable (fun q => arthurWeight dv (Y q)) →
      Measurable (fun p => arthurWeight dvL (YL p)) →
      Measurable (orbitFunction (GroupScheme.rationalPoints G)
        (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x)
        (unitTest (RationalLie.lattice M))) →
      Measurable (orbitFunction (GroupScheme.rationalPoints (M.cellLevi χ)) x
        (unitTest (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F ⁻¹'
          RationalLie.lattice M))) →
      weightedLieIntegral F (GroupScheme.rationalPoints G)
          (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F x) ν dv Y
          (unitTest (RationalLie.lattice M)) =
        weightedLieIntegral F (GroupScheme.rationalPoints (M.cellLevi χ)) x νL dvL YL
          (unitTest (GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F ⁻¹'
            RationalLie.lattice M))

end Langlands.Endoscopy.Weighted
