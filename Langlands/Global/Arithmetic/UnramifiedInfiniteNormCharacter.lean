import Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons
import Langlands.Global.AdelicFunctoriality.IdeleNormLift
import Langlands.Global.Arithmetic.HeckeCharacterNormKernel

/-! # Norm-kernel characters at unramified infinite places -/

noncomputable section

set_option autoImplicit false

universe uF uE

namespace Langlands.Global

open NumberField AdelicFunctoriality
open Langlands.Automorphic.Unramified (nonempty_infinitePlacesAbove)
open scoped NumberField.LiesOver InfiniteExtension

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]

/-- Every archimedean idele lifts through the norm in an extension unramified
at the infinite places. -/
theorem infiniteIdeleNorm_surjective_of_isUnramifiedAtInfinitePlaces :
    Function.Surjective (Units.map (infiniteAdeleNorm (K := F) (L := E))) := by
  classical
  intro x
  let w (v : InfinitePlace F) : InfinitePlacesAbove E v :=
    Classical.choice (nonempty_infinitePlacesAbove (E := E) v)
  let x' := MulEquiv.piUnits (M := fun v : InfinitePlace F => v.Completion) x
  let y (q : InfinitePlace E) : q.Completionˣ :=
    if q = (w (q.comap (algebraMap F E))).1 then
      Units.map (infiniteCompletionMap (algebraMap F E) q).toMonoidHom
        (x' (q.comap (algebraMap F E)))
    else 1
  refine ⟨MulEquiv.piUnits.symm y, ?_⟩
  apply Units.ext
  funext v
  change (∏ q : InfinitePlacesAbove E v, InfiniteExtension.localNorm v q.1
    (y q.1 : q.1.Completion)) = (x' v : v.Completion)
  rw [Finset.prod_eq_single (w v)]
  · have hcomap : (w v).1.comap (algebraMap F E) = v :=
      InfinitePlace.LiesOver.comap_eq (w v).1 v
    have hself : (w v).1 = (w ((w v).1.comap (algebraMap F E))).1 := by rw [hcomap]
    rw [show y (w v).1 = _ from ite_eq_left hself]
    change InfiniteExtension.localNorm v (w v).1
        (infiniteCompletionMap (algebraMap F E) (w v).1
          ((x' ((w v).1.comap (algebraMap F E))) : _)) = _
    let a : InfiniteAdeleRing F := fun t => (x' t : t.Completion)
    change InfiniteExtension.localNorm v (w v).1
        (infiniteCompletionMap (algebraMap F E) (w v).1
          (a ((w v).1.comap (algebraMap F E)))) = a v
    rw [infiniteCompletionMap_comap_eq v (w v).1 a,
      InfiniteExtension.localNorm_algebraMap,
      ((w v).1.isUnramified (k := F)).finrank_eq_one v, pow_one]
  · intro q _ hq
    have hcomap : q.1.comap (algebraMap F E) = v := InfinitePlace.LiesOver.comap_eq q.1 v
    have hne : ¬ q.1 = (w (q.1.comap (algebraMap F E))).1 := by
      rw [hcomap]
      exact fun he => hq (Subtype.ext he)
    simp [y, hne]
  · simp

namespace HeckeCharacter

/-- A Hecke character trivial on norms along an extension unramified at infinity
has trivial archimedean idele component. -/
theorem IsTrivialOnNorm.hasPrescribedInfinityComponent_one
    {η : HeckeCharacter F} (hη : η.IsTrivialOnNorm E) :
    η.HasPrescribedInfinityComponent 1 := by
  apply DFunLike.ext
  intro x
  obtain ⟨y, hy⟩ := infiniteIdeleNorm_surjective_of_isUnramifiedAtInfinitePlaces
    (F := F) (E := E) x
  let z := infiniteIdelesInclusion E y
  have hz : ideleClassNorm (K := F) (L := E) (QuotientGroup.mk z) =
      QuotientGroup.mk (infiniteIdelesInclusion F x) := by
    rw [ideleClassNorm_mk]
    apply congrArg QuotientGroup.mk
    apply Units.ext
    refine Prod.ext (congrArg Units.val hy) ?_
    exact map_one (finiteAdeleNorm (K := F) (L := E))
  change η (QuotientGroup.mk (infiniteIdelesInclusion F x)) = 1
  rw [← hz]
  exact hη (QuotientGroup.mk z)

end HeckeCharacter

end Langlands.Global
