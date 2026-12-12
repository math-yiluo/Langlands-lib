import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawa
import Langlands.AlgebraicGeometry.DvrSmoothFibers
import Langlands.GroupScheme.RelativeLevi.ParabolicBaseChange
import Langlands.Global.IntegralIwasawaFamilyReduction

/-! # Iwasawa decomposition by extending and lifting a flag -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.GroupScheme
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- Parabolicity on a field fibre persists on field points factoring through it. -/
private theorem parabolic_of_field_factor {S : Scheme.{u}} {P H : GroupScheme S}
    (i : P ⟶ H) (hH : IsReductive H) {E L : Type u} [Field E] [Field L]
    (b : Spec (CommRingCat.of E) ⟶ S) (hb : IsParabolicSubgroup ((GroupScheme.baseChange b).map i))
    (f : Spec (CommRingCat.of L) ⟶ S) (ψ : E →+* L)
    (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ b = f) :
    IsParabolicSubgroup ((GroupScheme.baseChange f).map i) := by
  let : Algebra E L := ψ.toAlgebra
  let a := Spec.map (CommRingCat.ofHom ψ)
  have hext := parabolicFieldExtensionStatement E L _ (hH.isConnectedReductive_baseChange b)
    _ _ hb
  change IsParabolicSubgroup ((GroupScheme.baseChange a).map ((GroupScheme.baseChange b).map i)) at hext
  let eP := Descent.pullbackComparison b a f hψ P
  let eH := Descent.pullbackComparison b a f hψ H
  have he : eP.inv ≫ (GroupScheme.baseChange a).map ((GroupScheme.baseChange b).map i) ≫ eH.hom =
      (GroupScheme.baseChange f).map i := by
    rw [Descent.pullbackComparison_naturality, Iso.inv_hom_id_assoc]
  simpa only [Iso.symm_hom, Category.assoc, he] using (hext.iso_comp eP.symm).comp_iso eH

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} (M : RationalBorelModel k B)

/-- Field points of the valuation ring factor through the generic or the closed point. -/
private theorem integralBorel_fieldParabolic (L : Type u) [Field L] [Algebra ↥𝒪[k] L] :
    IsParabolicSubgroup ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[k] L)).map M.integralBorelMap.hom) := by
  let R := ↥𝒪[k]
  let φ := algebraMap R L
  by_cases h : RingHom.ker φ = ⊥
  · have hinj := (RingHom.injective_iff_ker_eq_bot φ).mpr h
    have hgen : IsParabolicSubgroup ((GroupScheme.baseChange (Spec.algebraMap R k)).map
        M.integralBorelMap.hom) := by
      apply (IsParabolicSubgroup.comp_iso_iff _ M.model.genericIso).mp
      rw [M.integralBorelMap.generic_comm]
      exact M.isBorelPair.1.isParabolicSubgroup.iso_comp M.integralBorel.genericIso
    refine parabolic_of_field_factor _ M.model_reductive _ hgen _
      (IsFractionRing.lift hinj) ?_
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact IsFractionRing.lift_algebraMap hinj x
  · have hker : RingHom.ker φ = IsLocalRing.maximalIdeal R :=
      IsLocalRing.eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime h (RingHom.ker_isPrime φ))
    let ψ : IsLocalRing.ResidueField R →+* L :=
      Ideal.Quotient.lift _ φ (fun x hx => show x ∈ RingHom.ker φ from hker.symm ▸ hx)
    refine parabolic_of_field_factor _ M.model_reductive _
      M.specialFibre_borelPair.1.isParabolicSubgroup _ ψ ?_
    rw [IntegralModel.residueBaseMap, ← Spec.map_comp]
    rfl

/-- The rational Borel and the given integral level cover the group in this order. -/
theorem unramifiedBorelIwasawaDecomposition : UnramifiedBorelIwasawaDecomposition M := by
  have hg : Smooth (pullback.snd M.integralBorel.group.X.hom (Spec.algebraMap ↥𝒪[k] k)) :=
    (integralBorel_fieldParabolic M k).smooth
  have hs : Smooth (pullback.snd M.integralBorel.group.X.hom
      (Spec.algebraMap ↥𝒪[k] 𝓀[k])) := M.specialFibre_borelPair.1.1.smooth
  have hsm := Langlands.AlgebraicGeometry.smooth_of_generic_special_fibers ↥𝒪[k] k
    M.integralBorel.group.X.hom
  have hc : IsClosedImmersion M.integralBorelMap.hom.hom.hom.left := M.integralBorel_closed
  have : Mono M.integralBorelMap.hom.hom.hom := Over.mono_of_mono_left _
  obtain ⟨Q, q, hp, hf, hs', hqc, hfib⟩ :=
    Langlands.Global.IntegralIwasawaFamily.relativeParabolicQuotient ↥𝒪[k] _ _
      M.integralBorelMap.hom M.model_reductive hsm hc (integralBorel_fieldParabolic M)
  let := IsTopologicalAddGroup.rightUniformSpace k
  have := isUniformAddGroup_of_addCommGroup (G := k)
  intro g
  obtain ⟨b, x, hx⟩ := IntegralParabolicCovering.exists_parabolic_integral_factor
    M.model M.integralBorel M.integralBorelMap q hsm M.specialFibre_borelPair.1.1.connectedSpace
    hfib (M.points.symm g)
  rw [← M.borel_eq, ← M.level_eq]
  refine ⟨M.points (rationalPoints.map M.borelMap b), ⟨_, ⟨b, rfl⟩, rfl⟩,
    M.points (M.model.integralPointMap x), ⟨_, ⟨x, rfl⟩, rfl⟩, ?_⟩
  rw [← map_mul, hx, M.points.apply_symm_apply]

end Langlands.BaseChange.Unitary.PrincipalSeries
