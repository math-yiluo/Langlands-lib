import Langlands.Geometry.Building.RootFieldDescentValue
import Langlands.FieldTheory.HenselianSeparableDepthLattice

/-! # Lie vectors of root filtration groups in root-field coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    (f : S ⟶ T) (j : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap k L
local notation "G_L" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "T_L" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "j_L" => CategoryTheory.Functor.map (GroupScheme.baseChange b) j

attribute [local instance] rootsGaloisAction

private instance rootFieldFiltrationLieSeparable
    (β : roots
      (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (G := (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map j)) :
    Algebra.IsSeparable k (rootOrbitField k L j β) :=
  Algebra.isSeparable_tower_bot_of_isSeparable k (rootOrbitField k L j β) L

/-- **Lie vectors of root filtration groups.** For a relative root `a` without higher multiples
of a group whose maximal split torus has a maximal torus as centralizer, split by a finite
Galois extension, the intrinsic Lie vectors of the points of `U_{a,y,r}` are the images of the
valuation-depth lattice of the root field at depth `r - c`, for a constant `c`, under the
`k`-linear identification of the root field with the root weight space. -/
theorem exists_rootPointLieEquiv_filtration_iff
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    [IsAffine T.toGrp.X.left] [IsAffine S.toGrp.X.left]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    (hG : IsConnectedReductive G) (hj : IsMaximalTorus j) (hS : IsSplitTorus S.toGrp)
    [Mono (CommGroupScheme.groupHom f ≫ j).hom.hom.left]
    (hi : IsMaximalSplitTorus (CommGroupScheme.groupHom f ≫ j)) (hjc : IsClosedSubgroup j)
    (hcent : (torusCentralizer (CommGroupScheme.groupHom f ≫ j)).IsRepresentedBy j)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).toGrp)
    (hjL : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map j))
    {a : characterLattice S} (ha : a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ j))
    (hhigh : RelativeRoot.HasNoHigherRoots (CommGroupScheme.groupHom f ≫ j) a)
    (β : roots (T := T_L) (G := G_L) j_L) (hβ : β ∈ rootRestrictionFiber k L j f a)
    (horbit : MulAction.orbit (L ≃ₐ[k] L) β = rootRestrictionFiber k L j f a)
    (D : KPApartmentData (CommGroupScheme.groupHom f ≫ j) (IntegerValuation.order v))
    (C : CentralizerDatum (CommGroupScheme.groupHom f ≫ j))
    (hD : IntegerValuation.IsOmegaCompatible v D C) (y : D.Apartment) :
    ∃ c : ℝ, ∀ (r : ℝ) (g : rootGroupPoints (CommGroupScheme.groupHom f ≫ j) a),
      (g : rationalPoints G) ∈ D.filtration y a r ↔
        (rootOrbitFieldWeightSpaceLinearEquiv k L j f a hG hj hS hT ha.1 β horbit).symm
            (RelativeRoot.rootPointLieEquiv hS (CommGroupScheme.groupHom f ≫ j) ha.1 hhigh
              (Additive.ofMul g)) ∈
          FieldTheory.henselianSeparableDepthLattice v hH (rootOrbitField k L j β) (r - c) := by
  obtain ⟨c, hc⟩ := exists_filtration_eq_additiveRootFiltration k L f j v hv hH hG hj hS hi hjc
    hcent hT hjL ha hhigh β hβ horbit D C hD y
  refine ⟨c, fun r g => ?_⟩
  set e := (rootFieldCoordinatesOfOrbit k L f j hG hj hS hcent hT ha hhigh β hβ horbit).equiv
  set Lin := rootOrbitFieldWeightSpaceLinearEquiv k L j f a hG hj hS hT ha.1 β horbit
  set θ := RelativeRoot.rootPointLieEquiv hS (CommGroupScheme.groupHom f ≫ j) ha.1 hhigh
  have he : ∀ x, e (Multiplicative.ofAdd x) = (θ.symm (Lin x)).toMul := fun _ => rfl
  have hx : g = e (Multiplicative.ofAdd (Lin.symm (θ (Additive.ofMul g)))) := by
    rw [he, LinearEquiv.apply_symm_apply, AddEquiv.symm_apply_apply, toMul_ofMul]
  rw [hc r, mem_additiveRootFiltration, FieldTheory.mem_henselianSeparableDepthLattice]
  have hval := additiveRootValue_coordinate
    (FieldTheory.henselianSeparableAddValuation v hH (rootOrbitField k L j β)) e
    (Lin.symm (θ (Additive.ofMul g)))
  have key := (congrArg (fun z : rootGroupPoints (CommGroupScheme.groupHom f ≫ j) a =>
    additiveRootValue (FieldTheory.henselianSeparableAddValuation v hH (rootOrbitField k L j β))
      e (z : rationalPoints G)) hx).trans hval
  rw [key]
  exact ⟨fun h => h.2, fun h => ⟨g.2, h⟩⟩

/-- The same description for a maximal split torus `i` written as `f ≫ j`. -/
theorem exists_rootPointLieEquiv_filtration_iff'
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    [IsAffine T.toGrp.X.left] [IsAffine S.toGrp.X.left]
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    (hG : IsConnectedReductive G) (hj : IsMaximalTorus j) (hS : IsSplitTorus S.toGrp)
    (i : S.toGrp ⟶ G) [Mono i.hom.hom.left] (hit : CommGroupScheme.groupHom f ≫ j = i)
    (hi : IsMaximalSplitTorus i) (hjc : IsClosedSubgroup j)
    (hcent : (torusCentralizer i).IsRepresentedBy j)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).toGrp)
    (hjL : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map j))
    {a : characterLattice S} (ha : a ∈ relativeRoots i)
    (hhigh : RelativeRoot.HasNoHigherRoots i a)
    (β : roots (T := T_L) (G := G_L) j_L) (hβ : β ∈ rootRestrictionFiber k L j f a)
    (horbit : MulAction.orbit (L ≃ₐ[k] L) β = rootRestrictionFiber k L j f a)
    (D : KPApartmentData i (IntegerValuation.order v)) (C : CentralizerDatum i)
    (hD : IntegerValuation.IsOmegaCompatible v D C) (y : D.Apartment) :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E) (_ : Algebra.IsSeparable k E)
      (_ : FiniteDimensional k E) (Lin : E ≃ₗ[k] weightSpace i a) (c : ℝ),
      ∀ (r : ℝ) (g : rootGroupPoints i a),
        (g : rationalPoints G) ∈ D.filtration y a r ↔
          Lin.symm (RelativeRoot.rootPointLieEquiv hS i ha.1 hhigh (Additive.ofMul g)) ∈
            FieldTheory.henselianSeparableDepthLattice v hH E (r - c) := by
  subst hit
  obtain ⟨c, hc⟩ := exists_rootPointLieEquiv_filtration_iff k L f j v hv hH hG hj hS hi hjc hcent
    hT hjL ha hhigh β hβ horbit D C hD y
  exact ⟨rootOrbitField k L j β, inferInstance, inferInstance, inferInstance, inferInstance,
    rootOrbitFieldWeightSpaceLinearEquiv k L j f a hG hj hS hT ha.1 β horbit, c, hc⟩

end Langlands.Geometry.Building
