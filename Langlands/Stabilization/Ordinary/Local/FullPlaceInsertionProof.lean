import Langlands.Stabilization.Ordinary.Local.FullPlaceInsertion
import Langlands.Stabilization.Ordinary.Local.LocalTateTransportProof

/-! # Local compatibility at a unique place -/

open CategoryTheory NumberField IsDedekindDomain Langlands.Tate
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

open FundamentalClass

universe u

namespace FullPlace

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E]
  [Algebra F E] [IsGalois F E] {M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)}
  (P : FullPlace M)

local instance : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2

private theorem same : P.inclusion ≫ P.projection = 𝟙 M := by
  ext x
  let y := @Additive.toMul (P.w.1.adicCompletion E)ˣ (P.q.hom.hom x)
  change P.q.inv.hom (Additive.ofMul
    (ideleCoordinate P.w.1 (IdeleGroup.ofAdicCompletion (𝓞 E) E P.w.1 y))) = x
  rw [ideleCoordinate_ofAdicCompletion_self]
  exact ConcreteCategory.congr_hom P.q.hom_inv_id x

private theorem different (Q : FullPlace M) (hne : Q.w.1 ≠ P.w.1) :
    P.inclusion ≫ Q.projection = 0 := by
  ext x
  let y := @Additive.toMul (P.w.1.adicCompletion E)ˣ (P.q.hom.hom x)
  change Q.q.inv.hom (Additive.ofMul
    (ideleCoordinate Q.w.1 (IdeleGroup.ofAdicCompletion (𝓞 E) E P.w.1 y))) = 0
  rw [ideleCoordinate_ofAdicCompletion_of_ne hne]
  exact map_zero Q.q.inv.hom

private theorem naturality :
    groupCohomology.map (MonoidHom.id _) (A := M)
        (P.inclusion ≫ ideleQuotientCoefficients F E) 2 ≫
        decompositionRestriction P.v P.w.1 2 =
      groupCohomology.map P.dec P.q.hom 2 ≫ localIdeleClassMap P.v P.w.1 2 := by
  unfold decompositionRestriction localIdeleClassMap
  rw [← groupCohomology.map_comp, ← groupCohomology.map_comp]
  exact groupCohomology.map_congr rfl rfl 2

end FullPlace

/-- Local coordinates split and their normalized classes map to the global class. -/
theorem fullPlaceInsertion : FullPlaceInsertionStatement.{u} := by
  intro F E _ _ _ _ _ _ _ M P
  refine ⟨P.same, P.different, ?_⟩
  intro I c hcompat hform
  let : P.w.1.asIdeal.LiesOver P.v.asIdeal := P.w.2
  let : IsGalois (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    isGalois_adicCompletion P.v P.w.1
  let : FiniteDimensional (padicField P.v).Carrier (P.w.1.adicCompletion E) :=
    FiniteExtension.local_finite P.v P.w.1
  have hd : Function.Bijective P.dec := (uniquePlaceCompletionAutEquiv P.w P.unique).symm.bijective
  have ht := localTateTransport _ (I (residuePrime P.v)) (hform _) (padicField P.v)
    (P.w.1.adicCompletion E) _ P.dec hd M P.q
  refine ⟨ht.1, ?_⟩
  intro a ha
  refine ⟨ht.2 a ha, ?_⟩
  have inj : Function.Injective (decompositionRestriction P.v P.w.1 2) :=
    (LocalTateTransport.bijective P.dec hd (relativeIdeleClassRepresentation F E) _
      (Iso.refl _) 2).1
  apply inj
  exact (ConcreteCategory.congr_hom P.naturality a).trans
    ((localCompatibility_iff_classes I c).mp hcompat F E P.v P.w.1 _ ha)

end Langlands.Stabilization.Ordinary.Local
