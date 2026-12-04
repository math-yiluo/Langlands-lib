import Langlands.Cohomology.SemilinearQuasiEtaleConstantPullbackComp

/-!
# Presheaves of smooth cohomology with constant coefficients

Let `E : C ⥤ SemilinearGSpace G` be a diagram of continuous semilinear `G`-spaces whose
underlying arrows satisfy `QuasiEtaleTransfer`. The smooth cohomology with constant
coefficients of the objects of `E` and the pullback maps `constantSmoothCohomologyPullback`
along the underlying arrows of `E` form a presheaf on `C` with values in functors from modules
to smooth representations of `G` (`semilinearConstantSmoothCohomologyPresheaf`). Its
functoriality is `constantSmoothCohomologyPullback_id` and
`constantSmoothCohomologyPullback_comp`, applied after substituting the equalities of
underlying arrows given by functoriality of `E` and of the forgetful functor
(`constantSmoothCohomologyPullback_eq_id_of_eq`, `constantSmoothCohomologyPullback_comp_of_eq`).

The main instance is a diagram `T` of Hausdorff analytic spaces over a complete ultrametric
field `K` with étale arrows, followed by coefficient-equivariant scalar extension along
`e : K ⟶ L` (`coefficientConstantSmoothCohomologyPresheaf`). The lemmas
`etale_saturationInverse_map` and `etale_lift_saturationInverse_map` give the étaleness of
diagrams obtained from diagrams of saturated presentations through the inverse of the
saturation equivalence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Analytic Langlands.Analytic.SpaceOverField
open Langlands.Sheaf.Equivariant Langlands.Sheaf.Equivariant.TwistedOver
open Langlands.Cohomology.SemilinearQuasiEtaleGlobalComparison
open Langlands.Cohomology.SemilinearQuasiEtaleSmoothPullback

universe u v z w

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback

variable (R : Type (max (u + 1) (v + 1) z w)) [CommRing R]

set_option hygiene false in
local notation "M" => ModuleCat.{max (u + 1) (v + 1) z w} R

set_option hygiene false in
local notation "SR" => SmoothRep.{max (u + 1) (v + 1) z w, z, max (u + 1) (v + 1) z w} R

private theorem twistedHasSheafify₃ {G : Type z} [Group G] {W : SpaceOverField.{u, v}}
    (ρ : G →* Aut W) :
    HasSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M :=
  haveI := essentiallySmallSelf.{w} (TwistedOver varyingFieldQuasiEtale ρ)
  hasSheafifyEssentiallySmallSite _ M

private theorem twistedHasWeakSheafify₃ {G : Type z} [Group G] {W : SpaceOverField.{u, v}}
    (ρ : G →* Aut W) :
    HasWeakSheafify (twistedTopology ρ (varyingFieldQuasiEtaleTopology W)) M :=
  haveI := twistedHasSheafify₃.{u, v, z, w} R ρ
  inferInstance

set_option hygiene false in
/-- The constant smooth sheaf functor on the twisted compact-probe site of an action `P`. -/
local notation "CS" P => @discreteConstantSheaf _ _ _ _ _ (semilinearCompactLiftSystem P)
  (twistedTopology P (varyingFieldQuasiEtaleTopology _)) R _
  (twistedHasWeakSheafify₃.{u, v, z, w} R P) inferInstance

section Diagram

variable {G : Type z} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Laws

variable {X Y Z : SpaceOverField.{u, v}} (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρZ : G →* Aut Z)
  [refX : (semilinearCompactLiftSystem ρX).HasFiniteEquivariantRefinements
    (twistedTopology ρX (varyingFieldQuasiEtaleTopology X))]
  [refY : (semilinearCompactLiftSystem ρY).HasFiniteEquivariantRefinements
    (twistedTopology ρY (varyingFieldQuasiEtaleTopology Y))]
  [refZ : (semilinearCompactLiftSystem ρZ).HasFiniteEquivariantRefinements
    (twistedTopology ρZ (varyingFieldQuasiEtaleTopology Z))]

include refX in
/-- Along an endomorphism equal to the identity, with any proofs of its hypotheses, the
pullback map with constant coefficients is the identity. -/
theorem constantSmoothCohomologyPullback_eq_id_of_eq {f : X ⟶ X} (h : f = 𝟙 X)
    (hf : QuasiEtaleTransfer f)
    (hρ : ∀ g : G, (ρX g).asIso.hom ≫ f = f ≫ (ρX g).asIso.hom) (q : ℕ) :
    constantSmoothCohomologyPullback.{u, v, z, w} R hf ρX ρX hρ q = 𝟙 _ := by
  subst h
  exact constantSmoothCohomologyPullback_id.{u, v, z, w} R ρX hρ q

include refX refY refZ in
/-- Along an arrow `k` equal to a composite `f ≫ g`, with any proofs of the hypotheses, the
pullback map with constant coefficients is the map along `g` followed by the map along `f`. -/
theorem constantSmoothCohomologyPullback_comp_of_eq {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}
    (h : k = f ≫ g) (hf : QuasiEtaleTransfer f) (hg : QuasiEtaleTransfer g)
    (hk : QuasiEtaleTransfer k)
    (hρf : ∀ t : G, (ρX t).asIso.hom ≫ f = f ≫ (ρY t).asIso.hom)
    (hρg : ∀ t : G, (ρY t).asIso.hom ≫ g = g ≫ (ρZ t).asIso.hom)
    (hρk : ∀ t : G, (ρX t).asIso.hom ≫ k = k ≫ (ρZ t).asIso.hom) (q : ℕ) :
    constantSmoothCohomologyPullback.{u, v, z, w} R hk ρX ρZ hρk q =
      constantSmoothCohomologyPullback.{u, v, z, w} R hg ρY ρZ hρg q ≫
        constantSmoothCohomologyPullback.{u, v, z, w} R hf ρX ρY hρf q := by
  subst h
  exact constantSmoothCohomologyPullback_comp.{u, v, z, w} R hf hg ρX ρY ρZ hρf hρg hρk q

end Laws

set_option hygiene false in
local notation "ρS" P => (P : SemilinearGSpace.{u, v} G).obj.ρAut

variable {C : Type*} [Category C] (E : C ⥤ SemilinearGSpace.{u, v} G)
  (hE : ∀ {a b : C} (f : a ⟶ b), QuasiEtaleTransfer (SemilinearGSpace.forget.map (E.map f)))
  (ref : ∀ c : C, (semilinearCompactLiftSystem (ρS (E.obj c))).HasFiniteEquivariantRefinements
    (twistedTopology (ρS (E.obj c)) (varyingFieldQuasiEtaleTopology _)))

/-- Smooth cohomology with constant coefficients along a diagram `E` of continuous semilinear
`G`-spaces whose underlying arrows transfer quasi-étale test arrows: at an object `c`, the
functor sending a module `N` to `Hᵠ(E(c){G}, N)`; at an arrow `a : c ⟶ d`, the pullback map
`constantSmoothCohomologyPullback` along the underlying arrow of `E.map a`. -/
def semilinearConstantSmoothCohomologyPresheaf (q : ℕ) : Cᵒᵖ ⥤ (M ⥤ SR G) where
  obj c := (CS (ρS (E.obj c.unop))) ⋙ smoothCohomology.{u, v, z, w} (ρS (E.obj c.unop)) R q
  map {c d} a := constantSmoothCohomologyPullback.{u, v, z, w} R (hE a.unop)
    (ρS (E.obj d.unop)) (ρS (E.obj c.unop)) (SemilinearGSpace.forget_map_comm (f := E.map a.unop))
    (refX := ref d.unop) (refY := ref c.unop) q
  map_id c := constantSmoothCohomologyPullback_eq_id_of_eq.{u, v, z, w} R (ρS (E.obj c.unop))
    (refX := ref c.unop)
    (by rw [unop_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl) _ _ q
  map_comp {c d d'} a b := constantSmoothCohomologyPullback_comp_of_eq.{u, v, z, w} R
    (ρS (E.obj d'.unop)) (ρS (E.obj d.unop)) (ρS (E.obj c.unop))
    (refX := ref d'.unop) (refY := ref d.unop) (refZ := ref c.unop)
    (by rw [unop_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp])
    (hE b.unop) (hE a.unop) _ (SemilinearGSpace.forget_map_comm (f := E.map b.unop))
    (SemilinearGSpace.forget_map_comm (f := E.map a.unop)) _ q

@[simp]
theorem semilinearConstantSmoothCohomologyPresheaf_obj (q : ℕ) (c : Cᵒᵖ) :
    (semilinearConstantSmoothCohomologyPresheaf.{u, v, z, w} R E hE ref q).obj c =
      (CS (ρS (E.obj c.unop))) ⋙ smoothCohomology.{u, v, z, w} (ρS (E.obj c.unop)) R q :=
  rfl

/-- An endomorphism of `C` whose image under `E` has identity underlying arrow acts by the
identity on the presheaf. -/
theorem semilinearConstantSmoothCohomologyPresheaf_map_eq_id (q : ℕ) {c : C} (a : c ⟶ c)
    (ha : SemilinearGSpace.forget.map (E.map a) = 𝟙 _) :
    (semilinearConstantSmoothCohomologyPresheaf.{u, v, z, w} R E hE ref q).map a.op = 𝟙 _ :=
  constantSmoothCohomologyPullback_eq_id_of_eq.{u, v, z, w} R (ρS (E.obj c))
    (refX := ref c) ha _ _ q

end Diagram

section Saturation

open CompleteUltrametricField
open Langlands.Analytic.CompatibleAtlasPresentation
  (localizedSaturationFunctor localizedSaturationEquivalence)
open Langlands.Analytic.SaturatedAtlasPresentation (etale etale_comp etale_of_isIso)

variable {K : CompleteUltrametricField.{u}}

/-- The saturation of the image of an étale arrow `b` of saturated presentations under the
inverse of the saturation equivalence is étale: it is `b` conjugated by the counit
isomorphisms. -/
theorem etale_saturationInverse_map
    {Y X : Langlands.Analytic.SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}
      (K := K.carrier)} (b : Y ⟶ X) (hb : etale b) :
    etale ((localizedSaturationFunctor (K := K.carrier)).map
      ((localizedSaturationEquivalence (K := K.carrier)).inverse.map b)) := by
  have e : (localizedSaturationFunctor (K := K.carrier)).map
      ((localizedSaturationEquivalence (K := K.carrier)).inverse.map b) = _ :=
    (localizedSaturationEquivalence (K := K.carrier)).fun_inv_map _ _ b
  rw [e]
  exact etale_comp (etale_of_isIso _) (etale_comp hb (etale_of_isIso _))

/-- A diagram of saturated presentations with étale arrows, lifted through the inverse of the
saturation equivalence to Hausdorff compatible spaces, has arrows whose saturations are
étale. -/
theorem etale_lift_saturationInverse_map {I : Type*} [Category I]
    (B : I ⥤ Langlands.Analytic.SaturatedAtlasPresentation.LocalizedCategory.{u, max u v, max u v}
      (K := K.carrier))
    (hB : ∀ {a b : I} (f : a ⟶ b), etale (B.map f))
    (hT2 : ∀ c : I, fixedFieldHausdorffProperty.{u, v} K
      ((B ⋙ (localizedSaturationEquivalence (K := K.carrier)).inverse).obj c))
    {a b : I} (f : a ⟶ b) :
    etale ((localizedSaturationFunctor (K := K.carrier)).map ((ObjectProperty.lift _
      (B ⋙ (localizedSaturationEquivalence (K := K.carrier)).inverse) hT2).map f).hom) :=
  etale_saturationInverse_map.{u, v} (B.map f) (hB f)

end Saturation

section Coefficient

open CompleteUltrametricField
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation (GroundFieldExtensionEtaleStatement etale)

variable {K L : CompleteUltrametricField.{u}} (e : K ⟶ L)
  (hc : CoefficientActionContinuityStatement.{u, v, z})
  (G : Type z) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (φ : G →* CoefficientAutomorphisms e)
  (hφ : ∀ a : L, Continuous fun g : G => coefficientFieldMap (φ g) a)
  (hE : GroundFieldExtensionEtaleStatement.{u, u, max u v})

set_option hygiene false in
local notation "ρE" Z => ((coefficientSemilinearExtension e hc G φ hφ).obj Z).obj.ρAut

set_option hygiene false in
local notation "EF" => coefficientSemilinearExtension e hc G φ hφ

variable {C : Type*} [Category C] (T : C ⥤ (fixedFieldHausdorffProperty.{u, v} K).FullSubcategory)
  (hT : ∀ {a b : C} (f : a ⟶ b),
    etale ((localizedSaturationFunctor (K := K.carrier)).map (T.map f).hom))
  (ref : ∀ c : C, (semilinearCompactLiftSystem (ρE (T.obj c))).HasFiniteEquivariantRefinements
    (twistedTopology (ρE (T.obj c)) (varyingFieldQuasiEtaleTopology _)))

/-- Smooth cohomology with constant coefficients along a diagram `T` of Hausdorff spaces over
`K` with étale arrows, after coefficient-equivariant scalar extension: the presheaf
`semilinearConstantSmoothCohomologyPresheaf` of `T ⋙ coefficientSemilinearExtension`. At an
arrow it is `coefficientConstantSmoothCohomologyPullback`. -/
def coefficientConstantSmoothCohomologyPresheaf (q : ℕ) : Cᵒᵖ ⥤ (M ⥤ SR G) :=
  semilinearConstantSmoothCohomologyPresheaf.{u, v, z, w} R (T ⋙ EF)
    (fun f => quasiEtaleTransfer_coefficientSemilinearExtension_map e hc G φ hφ hE (T.map f)
      (hT f)) ref q

@[simp]
theorem coefficientConstantSmoothCohomologyPresheaf_obj (q : ℕ) (c : Cᵒᵖ) :
    (coefficientConstantSmoothCohomologyPresheaf.{u, v, z, w} R e hc G φ hφ hE T hT ref q).obj c =
      (CS (ρE (T.obj c.unop))) ⋙ smoothCohomology.{u, v, z, w} (ρE (T.obj c.unop)) R q :=
  rfl

/-- An endomorphism of `C` sent by `T` to the identity acts by the identity on the presheaf. -/
theorem coefficientConstantSmoothCohomologyPresheaf_map_eq_id (q : ℕ) {c : C} (a : c ⟶ c)
    (ha : T.map a = 𝟙 (T.obj c)) :
    (coefficientConstantSmoothCohomologyPresheaf.{u, v, z, w} R e hc G φ hφ hE T hT ref q).map
      a.op = 𝟙 _ :=
  semilinearConstantSmoothCohomologyPresheaf_map_eq_id.{u, v, z, w} R (T ⋙ EF)
    (fun f => quasiEtaleTransfer_coefficientSemilinearExtension_map e hc G φ hφ hE (T.map f)
      (hT f)) ref q a
    (by
      change SemilinearGSpace.forget.map ((EF).map (T.map a)) = 𝟙 _
      rw [ha, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id])

end Coefficient

end Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback
