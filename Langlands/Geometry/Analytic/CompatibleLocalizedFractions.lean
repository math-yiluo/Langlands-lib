import Langlands.Geometry.Analytic.LocalizedSaturationEquivalence
import Langlands.Geometry.Analytic.SaturatedRightFractionComposition
import Langlands.Geometry.Analytic.StrongIsoQuasiIso

/-! # Compatible strong representatives of localized analytic arrows -/

noncomputable section

open CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.CompatibleAtlasPresentation

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B : CompatibleAtlasPresentation.{u, v, v} K}

/-- An analytic arrow has a compatible strong numerator after an actual
full quasi-isomorphism of the source. The target is the supplied original
presentation. -/
def rightFractionRepresentative (f : localizationFunctor.obj A ⟶ localizationFunctor.obj B) :
    {r : (quasiIsomorphisms (K := K)).RightFraction A B //
      localizationFunctor.map r.s ≫ f = localizationFunctor.map r.f} := by
  let F := saturationFunctor (K := K)
  let R := localizedSaturationFunctor (K := K)
  let Q := SaturatedAtlasPresentation.localizationFunctor (K := K)
  let φ := SaturatedAtlasPresentation.rightFractionRepresentative (R.map f)
  let C : CompatibleAtlasPresentation.{u, v, v} K := ⟨φ.X'.presentation⟩
  let e := φ.X'.saturationIso
  let s : C ⟶ A := F.preimage (e.hom ≫ φ.s)
  let t : C ⟶ B := F.preimage (e.hom ≫ φ.f)
  have hs : F.map s = e.hom ≫ φ.s := F.map_preimage _
  have ht : F.map t = e.hom ≫ φ.f := F.map_preimage _
  have hsq : quasiIsomorphisms s := (quasiIsomorphisms_saturationFunctor_map_iff s).mp (by
    rw [hs]
    exact (SaturatedAtlasPresentation.quasiIsomorphisms (K := K)).comp_mem _ _
      (SaturatedAtlasPresentation.isQuasiIso_of_isIso e.hom) φ.hs)
  refine ⟨⟨s, hsq, t⟩, R.map_injective ?_⟩
  rw [Functor.map_comp, localizedSaturationFunctor_map, localizedSaturationFunctor_map, hs, ht,
    Q.map_comp, Q.map_comp, Category.assoc]
  have h := SaturatedAtlasPresentation.localizationFunctor_map_s_comp_localizedRightFraction φ
  rw [SaturatedAtlasPresentation.localizedRightFraction_representative] at h
  exact congrArg (fun k => Q.map e.hom ≫ k) h

end Langlands.Analytic.CompatibleAtlasPresentation
