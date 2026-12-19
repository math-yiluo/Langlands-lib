import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelStatement
import Langlands.GroupScheme.IntegralModel.ValuativeIntegralPoints
import Langlands.GroupScheme.Reductive.AffineSimplyConnectedCoverStatement
import Langlands.GroupScheme.Reductive.RelativeDerivedGroupProof
import Langlands.GroupScheme.Reductive.RelativeDerivedReduction
import Langlands.GroupScheme.Derived.RelativeMaximalTorusIntersection
import Langlands.GroupScheme.Derived.SplitTorusTransport
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.SimplyConnected.UniversalPropertyProof
import Langlands.GroupScheme.CentralIsogeny.BaseChange

/-! # The reductive model of the simply connected derived cover, from the relative cover -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- An actual derived subgroup stays one after composing with an isomorphism of the ambient
group. -/
theorem IsDerivedSubgroup.comp_iso_via_comap {S : Scheme.{u}} {D G G' : GroupScheme S} {d : D ⟶ G}
    (hd : IsDerivedSubgroup d) (e : G ≅ G') : IsDerivedSubgroup (d ≫ e.hom) := by
  refine ⟨hd.1.comp_iso e, ?_⟩
  rw [← derivedSubgroup_comap_iso e.symm, ← hd.2]
  have key : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom]
  have key' : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom]
  apply SubgroupFunctor.ext
  intro T
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change y ≫ (d ≫ e.hom).hom.hom = x at hy
    change y ≫ d.hom.hom = x ≫ e.inv.hom.hom
    rw [← hy, Grp.comp_hom_hom, Category.assoc, Category.assoc, key, Category.comp_id]
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change y ≫ d.hom.hom = x ≫ e.inv.hom.hom at hy
    change y ≫ (d ≫ e.hom).hom.hom = x
    rw [Grp.comp_hom_hom, ← Category.assoc, hy, Category.assoc, key', Category.comp_id]

/-- **The reductive model of the simply connected derived cover**, from the existence of
simply connected central covers of semisimple group schemes over an affine base. -/
theorem reductiveModelSimplyConnectedCover_of_affineSimplyConnectedCentralCover
    (h : AffineSimplyConnectedCentralCoverStatement.{u}) :
    ReductiveModelSimplyConnectedCoverStatement.{u} := by
  intro F _ _ _ _ G D C M hM d π hc
  obtain ⟨𝒟, j, ⟨hj, -, h𝒟, h𝒟ss, Q, q, hQ, hq⟩, -⟩ := relativeDerivedGroup _ M.group hM
  obtain ⟨𝒞, p, h𝒞, h𝒞sc, hp⟩ := h (↥𝒪[F]) 𝒟 h𝒟 h𝒟ss
  -- the generic fibre of the derived group is the derived group of `G`
  have hjη : IsDerivedSubgroup
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ M.genericIso.hom) :=
    (isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient j hj h𝒟 h𝒟ss q hQ hq
      (Spec.algebraMap (↥𝒪[F]) F)).comp_iso_via_comap M.genericIso
  let eD : D ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒟 :=
    hc.isDerivedSubgroup.iso hjη
  -- the generic fibre of the relative cover is a simply connected cover of `D`
  have hsc : IsSimplyConnected ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞) :=
    (fieldSimplyConnected_iff_geometricFiber 𝒞 (Spec.algebraMap (↥𝒪[F]) F)).2 (h𝒞sc _)
  have hDss : IsSemisimple D := hc.isSimplyConnectedCover.isSemisimple
  have hqη : IsCentralIsogeny ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    (hp.baseChange (Spec.algebraMap (↥𝒪[F]) F)).comp_iso eD.symm
  have hcov : IsSimplyConnectedCover
      ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) :=
    ⟨hDss, hsc, hqη, simplyConnectedCentralCoverUniversalProperty F _ D _ hsc hDss hqη⟩
  let eC : C ≅ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).obj 𝒞 :=
    hc.isSimplyConnectedCover.iso hcov
  have : IsAffineHom 𝒞.X.hom := h𝒞.isAffineHom
  have : Smooth 𝒞.X.hom := h𝒞.smooth
  let N : LocalFieldIntegralModel F C := { group := 𝒞, genericIso := eC.symm }
  have hcomm : (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ j) ≫ M.genericIso.hom =
      N.genericIso.hom ≫ π ≫ d := by
    change _ = eC.inv ≫ π ≫ d
    calc (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map (p ≫ j) ≫ M.genericIso.hom
        = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫
            ((baseChange (Spec.algebraMap (↥𝒪[F]) F)).map j ≫ M.genericIso.hom) := by
          rw [Functor.map_comp, Category.assoc]
      _ = (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv ≫ d := by
          rw [hc.isDerivedSubgroup.iso_inv_comp hjη]
      _ = eC.inv ≫ (eC.hom ≫ (baseChange (Spec.algebraMap (↥𝒪[F]) F)).map p ≫ eD.inv) ≫ d := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = eC.inv ≫ π ≫ d := by
          rw [hc.isSimplyConnectedCover.iso_hom_comp hcov]
  let φ : N.Hom M (π ≫ d) := ⟨p ≫ j, hcomm⟩
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsFinite p.hom.hom.left := hp.isFinite
  have : UniversallyClosed φ.hom.hom.hom.left := by
    change UniversallyClosed (p.hom.hom.left ≫ j.hom.hom.left)
    infer_instance
  exact ⟨N, h𝒞, φ.comap_integralPoints_of_universallyClosed⟩

end Langlands.GroupScheme
