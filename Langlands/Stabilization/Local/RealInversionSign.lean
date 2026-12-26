import Langlands.Stabilization.Local.RealInversionPlace
import Langlands.ClassFieldTheory.Global.IdeleClassGaloisDescentProof
import Langlands.ClassFieldTheory.Global.IdeleClassNormGaloisProductProof
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.InfiniteLocalGlobalArtinCompatibility

/-! # The obstruction at the real place -/

noncomputable section
namespace Langlands.Stabilization.Local.RealInversion

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.Artin
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField Classical

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]

private theorem compare_single (v : InfinitePlace F) (x : v.Completionˣ) :
    nyllIdeleClassEquiv F (IdeleGroup.infinitePlaceIdeleClass v x) =
      infiniteClassInclusion F v x := by
  rw [nyllIdeleClassEquiv_apply]
  change ideleClassMap F (IdeleGroup.equivAdeleRingUnits (IdeleGroup.infinitePlaceIdele v x)) =
    ideleClassMap F (infiniteIdeleInclusion F v x)
  apply congrArg (ideleClassMap F)
  apply (ideleProductEquiv F).injective
  apply Prod.ext
  · apply Units.ext
    funext t
    change (Pi.mulSingle (M := fun u : InfinitePlace F => u.Completionˣ) v x t).val =
      Pi.mulSingle (M := fun u : InfinitePlace F => u.Completion) v x.val t
    by_cases h : t = v
    · subst t
      simp
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
      rfl
  · exact map_one (IdeleGroup.finiteEquivFiniteAdeleUnits (K := F))

variable [Algebra F E] [Algebra.IsQuadraticExtension F E]
  {w : InfinitePlace E} (hw : w.IsRamified F) {σ : E ≃ₐ[F] E}

attribute [local instance] quadraticFinite

local instance : IsAbelianGalois F E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := E ≃ₐ[F] E)).mul_comm x y⟩

private theorem product_eq (hσ : σ ≠ 1) (x : IdeleClasses E) :
    ideleClassInclusion (K := F) (L := E) (ideleClassNorm (K := F) x) = normProduct σ x := by
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  have hu : (Finset.univ : Finset (E ≃ₐ[F] E)) = {1, σ} := by
    symm
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, card_aut,
      Finset.card_pair_eq_two_iff.mpr (Ne.symm hσ)]
  rw [ideleClassNormGaloisProduct F E x, hu, Finset.prod_pair (Ne.symm hσ), map_one]
  rfl

private theorem inclusion_neg_one :
    ideleClassInclusion (K := F) (L := E)
      (infiniteClassInclusion F (w.comap (algebraMap F E)) (-1)) =
      atComplex hw.isComplex (-1) := by
  let v := w.comap (algebraMap F E)
  let a := infiniteIdeleInclusion F v (-1)
  change ideleClassMap E (ideleInclusion (K := F) (L := E) a) =
    ideleClassMap E (infiniteIdeleInclusion E w (complexUnit hw.isComplex (-1)))
  apply congrArg (ideleClassMap E)
  apply Units.ext
  apply Prod.ext
  · funext t
    rw [ideleInclusion_val, adeleInclusion_infinite_apply]
    change infiniteCompletionMap (algebraMap F E) t
        (Pi.mulSingle (M := fun p : InfinitePlace F => p.Completion) v (-1)
          (t.comap (algebraMap F E))) =
      Pi.mulSingle (M := fun p : InfinitePlace E => p.Completion) w
        (complexUnit hw.isComplex (-1)).val t
    by_cases h : t = w
    · subst t
      have he : (complexUnit hw.isComplex (-1)).val = -1 := by
        change (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hw.isComplex).symm
          (-1 : ℂ) = -1
        simp
      rw [he, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, map_neg, map_one]
    · have hne : t.comap (algebraMap F E) ≠ v := fun ht => h (unique_above hw t ht)
      rw [Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne h, map_one]
  · ext1 q
    rw [ideleInclusion_val, adeleInclusion_finite_apply]
    exact map_one (FiniteExtension.completionMap (q.under (𝓞 F)) q)

include hw in
theorem not_norm_neg_one (hσ : σ ≠ 1) :
    atComplex hw.isComplex (-1) ∉ (normProduct σ).range := by
  rintro ⟨a, ha⟩
  let v := w.comap (algebraMap F E)
  have hn : infiniteClassInclusion F v (-1) ∈
      (AdelicFunctoriality.ideleClassNorm (K := F) (L := E)).toMonoidHom.range := by
    refine ⟨a, (ideleClassGaloisDescent F E).1 ?_⟩
    exact (product_eq hσ a).trans (ha.trans (inclusion_neg_one hw).symm)
  rw [← arithmeticFiniteArtin_ker_ideleClassNorm, MonoidHom.mem_ker, ← compare_single,
    arithmeticFiniteArtin_apply, ContinuousMulEquiv.symm_apply_apply] at hn
  change (arithmeticGlobalNormResidueMonoidHom F E).comp (IdeleGroup.infinitePlaceIdeleClass v)
    (-1 : v.Completionˣ) = 1 at hn
  rw [arithmeticGlobalNormResidueMonoidHom_comp_infinitePlaceIdeleClass,
    arithmeticChosenInfinitePlaceArtinMonoidHom_apply, inv_eq_one] at hn
  have hv : chosenInfinitePlaceAbove (L := E) v = w :=
    unique_above hw _ (chosenInfinitePlaceAbove_comap (L := E) v)
  exact chosenInfinitePlaceArtinMonoidHom_neg_one_ne_one_of_ramified
    (K := F) (L := E) v (hv.symm ▸ hw) hn

end Langlands.Stabilization.Local.RealInversion
