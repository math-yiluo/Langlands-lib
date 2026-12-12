import Langlands.ClassFieldTheory.Global.Artin.IdeleNormArtinComparison
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.IdeleNormComponents
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinBaseEquiv

/-! # Idèle norms under the comparison with adele-ring units -/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.AdelicFunctoriality
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField NumberField.LiesOver

namespace Langlands.ClassFieldTheory.Global.Artin

universe u v w x

section Lemmas

variable {K : Type u} {L : Type v} [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L]

private def finiteAboveEquiv (p : HeightOneSpectrum (𝓞 K)) :
    {q : HeightOneSpectrum (𝓞 L) // _root_.finitePlaceBelow (K := K) q = p} ≃
      FinitePlacesAbove L p :=
  Equiv.subtypeEquivRight fun q => ⟨
    fun h => ⟨(congrArg HeightOneSpectrum.asIdeal h).symm⟩,
    fun _h => HeightOneSpectrum.ext (q.asIdeal.over_def p.asIdeal).symm⟩

private def infiniteAboveEquiv (p : NumberField.InfinitePlace K) :
    {q : NumberField.InfinitePlace L // _root_.infinitePlaceBelow (K := K) q = p} ≃
      InfinitePlacesAbove L p :=
  Equiv.subtypeEquivRight fun _q => ⟨
    fun h => ⟨congrArg (fun w : NumberField.InfinitePlace K => w.val) h⟩,
    fun h => Subtype.ext h.1⟩

/-- The unit-group comparison carries the idèle norm to the norm on the
units of the actual adele ring. -/
theorem equivAdeleRingUnits_norm (a : _root_.IdeleGroup L) :
    _root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.norm K L a) =
      ideleNorm (K := K) (_root_.IdeleGroup.equivAdeleRingUnits a) := by
  classical
  apply Units.ext
  apply Prod.ext
  · funext p
    change ((_root_.IdeleGroup.infiniteComponent p (_root_.IdeleGroup.norm K L a) : p.Completionˣ) :
        p.Completion) =
      ∏ q : InfinitePlacesAbove L p, InfiniteExtension.localNorm p q.1
        (_root_.IdeleGroup.infiniteComponent q.1 a : q.1.Completion)
    rw [_root_.IdeleGroup.infiniteComponent_norm_eq_prod]
    push_cast
    refine Finset.prod_equiv (infiniteAboveEquiv p) ?_ ?_
    · simp
    · intro q _
      rfl
  · apply FiniteAdeleRing.ext
    intro p
    change ((_root_.IdeleGroup.finiteComponent p (_root_.IdeleGroup.norm K L a) :
        (p.adicCompletion K)ˣ) : p.adicCompletion K) =
      ∏ q : FinitePlacesAbove L p, FiniteExtension.localNorm p q.1
        (_root_.IdeleGroup.finiteComponent q.1 a : q.1.adicCompletion L)
    rw [_root_.IdeleGroup.finiteComponent_norm_eq_prod]
    push_cast
    refine Finset.prod_equiv (finiteAboveEquiv p) ?_ ?_
    · simp
    · intro q _
      rfl

/-- The comparison of idèle class groups commutes with the norm. -/
theorem nyllIdeleClassEquiv_norm (a : _root_.IdeleClassGroup L) :
    nyllIdeleClassEquiv K (_root_.ideleClassNorm K L a) =
      ideleClassNorm (K := K) (nyllIdeleClassEquiv L a) := by
  refine QuotientGroup.induction_on a (fun x => ?_)
  change QuotientGroup.mk (_root_.IdeleGroup.equivAdeleRingUnits (_root_.IdeleGroup.norm K L x)) =
    QuotientGroup.mk (ideleNorm (K := K) (_root_.IdeleGroup.equivAdeleRingUnits x))
  exact congrArg QuotientGroup.mk (equivAdeleRingUnits_norm x)

variable [FiniteDimensional K L] [IsAbelianGalois K L]

/-- In the actual idèle class group, the Artin kernel is the image of the
idèle class norm from the abelian extension. -/
theorem arithmeticFiniteArtin_ker_ideleClassNorm :
    (arithmeticFiniteArtin K L).ker =
      (AdelicFunctoriality.ideleClassNorm (K := K) (L := L)).toMonoidHom.range := by
  rw [arithmeticFiniteArtin_ker]
  ext c
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨nyllIdeleClassEquiv L a, (nyllIdeleClassEquiv_norm a).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (nyllIdeleClassEquiv L).surjective a
    exact ⟨_, ⟨b, rfl⟩, nyllIdeleClassEquiv_norm b⟩

/-- Arithmetic Artin symbols commute with the norm and restriction maps
in a square of number fields. -/
theorem arithmeticFiniteArtin_norm_restriction
    {M : Type w} {N : Type x} [Field M] [NumberField M] [Field N] [NumberField N]
    [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]
    [Algebra L N] [IsScalarTower K L N] [FiniteDimensional M N] [IsAbelianGalois M N]
    (a : IdeleClasses M) :
    ((AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictScalarsHom K))
      (arithmeticFiniteArtin M N a) =
        arithmeticFiniteArtin K L (AdelicFunctoriality.ideleClassNorm (K := K) a) := by
  obtain ⟨b, rfl⟩ := (nyllIdeleClassEquiv M).surjective a
  rw [← nyllIdeleClassEquiv_norm]
  have h := DFunLike.congr_fun
    (globalIdeleClassArtinMonoidHom_norm_restriction
      (K := K) (L := L) (M := M) (N := N)) b
  simp only [MonoidHom.comp_apply,
    globalIdeleClassArtinMonoidHom_eq_globalNormResidueMonoidHom] at h
  simp only [arithmeticFiniteArtin_apply, ContinuousMulEquiv.symm_apply_apply,
    arithmeticGlobalNormResidueMonoidHom_apply, map_inv, MonoidHom.comp_apply, h]

end Lemmas

/-- The comparison of idèle norms and the resulting functoriality of the
arithmetic Artin map on actual idèle classes. -/
theorem ideleNormArtinComparison
    (K : Type u) (L : Type v) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] :
    IdeleNormArtinComparison.{u, v, w, x} K L := by
  refine ⟨equivAdeleRingUnits_norm, nyllIdeleClassEquiv_norm, ?_, ?_⟩
  · intro _ _
    exact arithmeticFiniteArtin_ker_ideleClassNorm
  · intro _ _ M N _ _ _ _ _ _ _ _ _ _ _ _ a
    exact arithmeticFiniteArtin_norm_restriction (M := M) (N := N) a

end Langlands.ClassFieldTheory.Global.Artin
