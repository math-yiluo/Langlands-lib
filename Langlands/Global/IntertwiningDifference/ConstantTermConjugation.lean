import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.AdelicSubgroupQuotientTransport
import Langlands.Automorphic.GroupSchemeConstantTermConjugation
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyReduction

/-! # Constant terms along rationally conjugate subgroups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- For a left `G(F)`-invariant function, evaluation at the chosen representative of a class of
`A(F) \ A(𝔸)` agrees with evaluation at any representative of that class. -/
theorem apply_out_mk_mul (A : GroupScheme.SubgroupFunctor G) {f : AdelicGroupPoints F G → ℂ}
    (hf : ∀ z ∈ rationalSubgroup F G, ∀ x, f (z * x) = f x)
    (x : AdelicSubgroupPoints.adelicPoints F G A) (y : AdelicGroupPoints F G) :
    f ((Quotient.out (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G A) x) :
      AdelicSubgroupPoints.adelicPoints F G A).val * y) = f (x.val * y) := by
  set o := (Quotient.out (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G A) x) :
      AdelicSubgroupPoints.adelicPoints F G A) with ho
  have hrel : x * o⁻¹ ∈ AdelicSubgroupPoints.rationalSubgroup F G A := by
    have h := Quotient.exact (Quotient.out_eq
      (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G A) x))
    exact QuotientGroup.rightRel_apply.mp h
  obtain ⟨r, hr⟩ := hrel
  have hγ : ((x * o⁻¹ : AdelicSubgroupPoints.adelicPoints F G A) : AdelicGroupPoints F G) ∈
      rationalSubgroup F G := by
    rw [← hr]
    exact ⟨r.val, rfl⟩
  have hγ' := (rationalSubgroup F G).inv_mem hγ
  have hx : o.val = ((x * o⁻¹ : AdelicSubgroupPoints.adelicPoints F G A) :
      AdelicGroupPoints F G)⁻¹ * x.val := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
    group
  rw [hx, mul_assoc]
  exact hf _ hγ' _

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Let `j : H → G` be a closed subgroup and `s` a rational point of `G` such that the conjugate
`s H s⁻¹` has compact rational quotient `(s H s⁻¹)(F) \ (s H s⁻¹)(𝔸)`. For a left `G(F)`-invariant
function `f`, the normalized constant term of `f` along `s H s⁻¹` at `s g` is the normalized
constant term along `H` at `g`. -/
theorem subgroupConstantTerm_comp_innerIso (j : H ⟶ G) [IsAffine H.X.left]
    [IsClosedImmersion j.hom.hom.left] (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
    [IsClosedImmersion (j ≫ (G.innerIso s).hom).hom.hom.left]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G
      (SubgroupFunctor.range (j ≫ (G.innerIso s).hom)))]
    (f : AdelicGroupPoints F G → ℂ) (hf : ∀ z ∈ rationalSubgroup F G, ∀ x, f (z * x) = f x)
    (g : AdelicGroupPoints F G) :
    subgroupConstantTerm F (j ≫ (G.innerIso s).hom) f (innerAdelicPoint F G s * g) =
      subgroupConstantTerm F j f g := by
  set e := G.innerIso s with he
  set V₁ := SubgroupFunctor.range (j ≫ e.hom) with hV₁
  have hV : SubgroupFunctor.range j = V₁.comap e.hom :=
    SubgroupFunctor.range_eq_comap_of_iso_square e (Iso.refl H) (i := j) (i' := j ≫ e.hom)
      (by simp)
  have hV₁c : IsClosed (AdelicSubgroupPoints.adelicPoints F G V₁ : Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_range F G _
  let average (A : G.SubgroupFunctor)
      (hA : IsClosed (AdelicSubgroupPoints.adelicPoints F G A : Set (AdelicGroupPoints F G)))
      (y : AdelicGroupPoints F G) : ℂ :=
    let : IsClosed (AdelicSubgroupPoints.adelicPoints F G A : Set (AdelicGroupPoints F G)) := hA
    ∫ x, f ((Quotient.out x : AdelicSubgroupPoints.adelicPoints F G A).val * y)
      ∂AdelicSubgroupPoints.normalizedRationalQuotientHaarMeasure F G A
  have hAvg {A B : G.SubgroupFunctor} (hAB : A = B)
      (hA : IsClosed (AdelicSubgroupPoints.adelicPoints F G A : Set (AdelicGroupPoints F G)))
      (hB : IsClosed (AdelicSubgroupPoints.adelicPoints F G B : Set (AdelicGroupPoints F G)))
      (y : AdelicGroupPoints F G) :
      average A hA y = average B hB y := by
    subst B
    rfl
  have hcomapc : IsClosed (AdelicSubgroupPoints.adelicPoints F G (V₁.comap e.hom) :
      Set (AdelicGroupPoints F G)) :=
    AdelicSubgroupPoints.isClosed_adelicPoints_comap F e V₁
  have h0 : subgroupConstantTerm F j f g = average (V₁.comap e.hom) hcomapc g :=
    hAvg hV (AdelicSubgroupPoints.isClosed_adelicPoints_range F G j) hcomapc g
  have h1 : subgroupConstantTerm F (j ≫ e.hom) f (innerAdelicPoint F G s * g) =
      average V₁ hV₁c (innerAdelicPoint F G s * g) := rfl
  rw [h0, h1]
  simp only [average]
  rw [← AdelicSubgroupPoints.integral_comp_rationalQuotientIso F e V₁
    (fun y => f ((Quotient.out y : AdelicSubgroupPoints.adelicPoints F G V₁).val *
      (innerAdelicPoint F G s * g)))]
  congr 1
  funext x
  induction x using Quotient.inductionOn with
  | _ u =>
    change f ((Quotient.out (LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G V₁)
        (AdelicSubgroupPoints.adelicSubgroupIso F e V₁ u)) :
          AdelicSubgroupPoints.adelicPoints F G V₁).val * (innerAdelicPoint F G s * g)) =
      f ((Quotient.out (LeftCosetSpace.mk
        (AdelicSubgroupPoints.rationalSubgroup F G (V₁.comap e.hom)) u) :
          AdelicSubgroupPoints.adelicPoints F G (V₁.comap e.hom)).val * g)
    rw [apply_out_mk_mul V₁ hf, apply_out_mk_mul (V₁.comap e.hom) hf]
    have hconj : ((AdelicSubgroupPoints.adelicSubgroupIso F e V₁ u :
        AdelicSubgroupPoints.adelicPoints F G V₁) : AdelicGroupPoints F G) =
        innerAdelicPoint F G s * u.val * (innerAdelicPoint F G s)⁻¹ :=
      affinePointsTarget_innerIso_hom F G s u.val
    have hs : innerAdelicPoint F G s ∈ rationalSubgroup F G := by
      rw [innerAdelicPoint_eq_rational]
      exact ⟨_, rfl⟩
    rw [hconj]
    calc f (innerAdelicPoint F G s * u.val * (innerAdelicPoint F G s)⁻¹ *
          (innerAdelicPoint F G s * g))
        = f (innerAdelicPoint F G s * (u.val * g)) := by group
      _ = f (u.val * g) := hf _ hs _

end Langlands.Global.AdelicGroupPoints
