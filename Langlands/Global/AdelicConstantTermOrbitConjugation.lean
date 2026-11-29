import Langlands.Global.AdelicCompactConstantTermCovariance
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicExponentPolynomials
import Langlands.Global.AdelicCharacterParameterPullback

/-! # Rational conjugation of constant terms and their polynomial orbits -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam target : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "TargetIndex" => StandardIndex F G target.i target.ν
local notation "Points" => AdelicGroupPoints F G

/-- Compatibility of a parabolic morphism with the actual split components
sends positive split points to positive split points. -/
theorem map_mem_positiveSplitComponent {J : Idx} {Q : TargetIndex}
    (j : target.P Q ⟶ fam.P J) (a : target.A Q ⟶ fam.A J)
    (ha : CommGroupScheme.groupHom a ≫ fam.a J ≫ fam.l J = target.a Q ≫ target.l Q ≫ j)
    {x : AdelicGroupPoints F (target.P Q)} (hx : x ∈ target.positiveSplitComponent Q) :
    map F (target.P Q) (fam.P J) j x ∈ fam.positiveSplitComponent J := by
  obtain ⟨s, hs, hsx⟩ := hx
  have he : map F (target.A Q).toGrp (target.P Q) (target.a Q ≫ target.l Q) s = x := hsx
  let t := map F (target.A Q).toGrp (fam.A J).toGrp (CommGroupScheme.groupHom a) s
  refine ⟨t, PositiveRealTorus.map_intrinsicSubgroup_le F (target.A Q) (fam.A J) a ⟨s, hs, rfl⟩, ?_⟩
  change map F (fam.A J).toGrp (fam.P J) (fam.a J ≫ fam.l J) t =
    map F (target.P Q) (fam.P J) j x
  dsimp only [t]
  rw [← map_comp_apply_of_hom, ← he, ← map_comp_apply_of_hom, Category.assoc, ha]

/-- A positive split shift at the new parabolic is conjugate to the shift
at its image under the compatible parabolic morphism. -/
theorem map_conjugateParabolic_apply {J : Idx} {Q : TargetIndex}
    (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (j : target.P Q ⟶ fam.P J)
    (hj : target.p Q ≫ (G.innerIso g).hom = j ≫ fam.p J)
    (x : AdelicGroupPoints F (target.P Q)) :
    map F (fam.P J) G (fam.p J) (map F (target.P Q) (fam.P J) j x) =
      innerAdelicPoint F G g * map F (target.P Q) G (target.p Q) x * (innerAdelicPoint F G g)⁻¹ := by
  rw [← map_comp_apply_of_hom, ← hj, map_comp_apply_of_hom]
  exact affinePointsTarget_innerIso_hom F G g _

/-- Rational conjugation carries polynomial orbits of the original exponent to
polynomial orbits of its pullback, with the same degree bound. -/
def PolynomialOrbitConjugationStatement : Prop :=
  ∀ (J : Idx) (Q : TargetIndex) (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (j : target.P Q ⟶ fam.P J) (a : target.A Q ⟶ fam.A J),
    target.p Q ≫ (G.innerIso g).hom = j ≫ fam.p J →
    CommGroupScheme.groupHom a ≫ fam.a J ≫ fam.l J = target.a Q ≫ target.l Q ≫ j →
    ∀ (ν : ComplexCharacterParameter F (fam.P J)) (n : ℕ) (f : Points → ℂ),
      fam.HasPolynomialOrbit J ν n f →
      target.HasPolynomialOrbit Q (parameterRestrict j ν) n (fun y => f (innerAdelicPoint F G g * y))

theorem polynomialOrbitConjugation : fam.PolynomialOrbitConjugationStatement target := by
  intro J Q g j a hj ha ν n f hf y
  let t := innerAdelicPoint F G g
  obtain ⟨poly, hpoly, heval⟩ := hf (t * y)
  let L := realCharacterDualMap F (target.P Q) (fam.P J) j
  refine ⟨poly ∘ L, polynomialFunctions_comp_linear L hpoly, fun x hx => ?_⟩
  let v := map F (target.P Q) (fam.P J) j x
  have hv : v ∈ fam.positiveSplitComponent J := fam.map_mem_positiveSplitComponent target j a ha hx
  have h := heval v hv
  change f (t * (map F (target.P Q) G (target.p Q) x * y)) *
      parameterPower F (target.P Q) (-(parameterRestrict j ν)) x =
    poly (L (characterLog F (target.P Q) x))
  change f (map F (fam.P J) G (fam.p J) v * (t * y)) * parameterPower F (fam.P J) (-ν) v =
    poly (characterLog F (fam.P J) v) at h
  have hshift :
      map F (fam.P J) G (fam.p J) v * (t * y) = t * (map F (target.P Q) G (target.p Q) x * y) := by
    rw [show map F (fam.P J) G (fam.p J) v =
      t * map F (target.P Q) G (target.p Q) x * t⁻¹ from fam.map_conjugateParabolic_apply target g j hj x,
      mul_assoc _ t⁻¹, inv_mul_cancel_left, mul_assoc]
  rw [hshift, characterLog_map] at h
  rw [← map_neg, parameterPower_pullback]
  exact h

/-- Constant terms along rationally conjugate radicals are left translates
of one another on continuous rational-invariant functions. -/
theorem constantTerm_eq_of_radicalConjugation (J : Idx) (Q : TargetIndex)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    (h : SubgroupFunctor.range (target.iU Q ≫ target.p Q) =
      (SubgroupFunctor.range (fam.iU J ≫ fam.p J)).comap (G.innerIso g).hom)
    (f : ContinuousRationalFunctions F G) (y : Points) :
    target.constantTerm Q (evaluate F G f) y =
      fam.constantTerm J (evaluate F G f) (innerAdelicPoint F G g * y) := by
  let V := SubgroupFunctor.range (fam.iU J ≫ fam.p J)
  let U := SubgroupFunctor.range (target.iU Q ≫ target.p Q)
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F G V : Set Points) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (fam.iU J ≫ fam.p J)
  have : IsClosed (AdelicSubgroupPoints.adelicPoints F G U : Set Points) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G (target.iU Q ≫ target.p Q)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V) :=
    fam.compactSpace_radicalRationalQuotient J
  change subgroupConstantTerm F (target.iU Q ≫ target.p Q) (evaluate F G f) y =
    subgroupConstantTerm F (fam.iU J ≫ fam.p J) (evaluate F G f) (innerAdelicPoint F G g * y)
  rw [subgroupConstantTerm_eq_continuousConstantTerm, subgroupConstantTerm_eq_continuousConstantTerm]
  symm
  simpa only [inv_mul_cancel_left] using
    constantTerm_comap_innerIso F G g V U h f (innerAdelicPoint F G g * y)

end Langlands.Global.StandardParabolicFamily
