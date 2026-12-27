import Langlands.Stabilization.Geometric.Descent.DescendantLevels
import Langlands.Stabilization.Geometric.Descent.TrivialQuotient
import Langlands.Stabilization.Geometric.Descent.OrbitAdmissibility
import Langlands.Stabilization.Geometric.Descent.FibreSlice
import Langlands.Stabilization.Geometric.Descent.LocalizeDescendant

/-! # Hyperspecial levels on a rational slice -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison Global Global.AdelicGroupPoints

section Model

variable {F L R : Type u} [Field F] [Field L] [Algebra F L]
    [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    {A B : GroupScheme (Spec (CommRingCat.of F))}
    (e : A ≅ B) (M : IntegralModel R L (baseChanged F L B))

/-- Reidentify the generic fibre using the given isomorphism over the ground field. -/
def pullModel : IntegralModel R L (baseChanged F L A) where
  group := M.group
  genericIso := M.genericIso ≪≫ (baseChange (baseMap F L)).mapIso e.symm

theorem pullModel_points :
    (pullModel e M).coefficientIntegralPoints F L =
      (M.coefficientIntegralPoints F L).comap (A.affinePointsTarget e.hom (CommAlgCat.of F L)) := by
  let N := pullModel e M
  let φ : N.Hom M ((baseChange (baseMap F L)).map e.hom) :=
    ⟨𝟙 M.group, by simp [N, pullModel]⟩
  have he (x : M.integralSections) : M.coefficientPointMap F L x =
      A.affinePointsTarget e.hom (CommAlgCat.of F L) (N.coefficientPointMap F L x) := by
    have hh := IntegralModel.Hom.coefficientPointMap_naturality F L N φ x
    have hi : rationalPoints.map φ.hom x = x := by
      change rationalPoints.map (𝟙 M.group) x = x
      rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
    rw [hi] at hh
    exact hh
  ext a
  rw [Subgroup.mem_comap, IntegralModel.mem_coefficientIntegralPoints,
    IntegralModel.mem_coefficientIntegralPoints]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, he x⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    rw [he] at hx
    have hh := congrArg (B.affinePointsTarget e.inv (CommAlgCat.of F L)) hx
    simpa only [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] using hh

end Model

variable {F : Type u} [Field F] [NumberField F]

theorem IsHyperspecial.comap_iso {A B : GroupScheme (Spec (CommRingCat.of F))}
    {v : FinitePlace F} {K : Subgroup (FinitePlaceGroupPoints F B v)}
    (h : IsHyperspecial v K) (e : A ≅ B) :
    IsHyperspecial v (K.comap (A.affinePointsTarget e.hom (placeCompletion F (.inr v)))) := by
  obtain ⟨M, hM, rfl⟩ := h
  exact ⟨pullModel e M, hM, pullModel_points e M⟩

variable {G H Q : GlobalKGroup F} {q : GlobalCentralExtension G Q}
    {S : Finset (Place F)} {i : G.Index} {s : (G.component i).points} {l : H.Index}

namespace GlobalDescendant

variable (E : GlobalDescendant q s H l)

/-- The identification with the descendant calculated upstairs for the identity quotient. -/
theorem upstairs (hc : RationalComponentRatioStatement.{u}) :
    ∃ e : (H.component l).G ≅ descendant (G.component i).reductive s (𝟙 (G.component i).G),
      e.hom ≫ descendantι (G.component i).reductive s (𝟙 _) = E.inclusion := by
  let a := q.toCentralExtension.componentQuotient i
  let b := TrivialQuotient.quotient (G.component i).reductive
  have h₁ := (hc F _ _ _ _ _ a s).1
  have h₂ := (hc F _ _ _ _ _ b s).1
  have hs : rationalPoints.map (𝟙 (G.component i).G) s = s := by
    rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  rw [hs] at h₂
  have he := E.inclusion_represents
  rw [← h₁, h₂] at he
  have hd : (SubgroupFunctor.range (descendantι (G.component i).reductive s (𝟙 _))).IsRepresentedBy
      (descendantι (G.component i).reductive s (𝟙 _)) :=
    ⟨(descendantι_closed _ _ _).mono_overHom, rfl⟩
  exact ⟨he.isoOfIsRepresentedBy hd, he.isoOfIsRepresentedBy_hom_comp hd⟩

theorem levels_hyperspecial (hc : RationalComponentRatioStatement.{u})
    (hl : DescendantLevelsStatement.{u}) (hs : (G.component i).Semisimple s)
    (ha : Admissible F S {localizePolynomial F S (weylPolynomial (G.component i).reductive s)})
    {K : Levels (G.component i).G} (hK : HyperspecialOutside S K)
    {g : AdelicGroupPoints F (G.component i).G} (hg : ConjugatesOutside S K s g) :
    HyperspecialOutside S (E.levels K g) := by
  have hcar : CarriesOutside (𝟙 (G.component i).G) S K s g := by
    rw [CarriesOutside, TrivialQuotient.levels, AdelicGroupPoints.map_apply,
      affinePointsTarget_apply, Grp.id_hom_hom, Category.comp_id]
    exact hg
  have h := (hl F _ _ _ _ _ (TrivialQuotient.quotient (G.component i).reductive) S K s hK
    (((G.component i).semisimple_iff _).mp hs) ha g hcar).2.2.1
  obtain ⟨e, he⟩ := E.upstairs hc
  intro v hv
  have heq : E.levels K g (.inr v) =
      (descendantLevels (G.component i).reductive s (𝟙 _) K g (.inr v)).comap
        ((H.component l).G.affinePointsTarget e.hom (placeCompletion F (.inr v))) := by
    ext u
    rw [E.mem_levels, Subgroup.mem_comap, mem_descendantLevels, ← he]
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  rw [heq]
  exact (h v hv).comap_iso e

end GlobalDescendant

variable {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
    {e : A.Γ} {K : ∀ i, Levels (G.component i).G} {d : RationalFibre q (A.semisimple e)}
    (p : RationalFibre.BoundedRep K d)

include p in
theorem RationalFibre.BoundedRep.hyperspecial (E : GlobalDescendant q p.s H l)
    (hc : RationalComponentRatioStatement.{u}) (hl : DescendantLevelsStatement.{u})
    (hadm : A.admissibleΓ e) (hK : HyperspecialOutside S (K p.i)) :
    HyperspecialOutside S (E.levels (K p.i) p.g) := by
  apply E.levels_hyperspecial hc hl p.semisimple _ hK p.conjugates
  unfold DistributionBasis.admissibleΓ GlobalKGroup.AdmissibleSet at hadm
  rw [p.orbit_eq T.arch, q.globalKernel.weylTuple_image_orbit, G.weylTuple_rationalAt] at hadm
  exact hadm

end Langlands.Stabilization.Geometric.Descent
