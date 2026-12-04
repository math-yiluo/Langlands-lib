import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundStatement
import Langlands.AlgebraicGeometry.Modules.ClosedImmersionArithmeticGenus
import Langlands.AlgebraicGeometry.Picard.ProperPicardFieldExtension
import Langlands.AlgebraicGeometry.Picard.ProperPicardTorsionCohomology
import Mathlib.Algebra.Module.ZMod
import WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension

/-! # Reduction of the Picard torsion bound to a reduced geometric curve -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

namespace Langlands.AbelianScheme

private theorem curve_torsion_field_reduction_dim {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 1) :
    let t := Spec.algebraMap k (AlgebraicClosure k)
    let Xbar := pullback p t
    topologicalKrullDim Xbar ≤ 1 ∧ topologicalKrullDim Xbar.nilradical.subscheme ≤ 1 := by
  let t := Spec.algebraMap k (AlgebraicClosure k)
  let Xbar := pullback p t
  have hbar : topologicalKrullDim Xbar ≤ 1 :=
    (topologicalKrullDim_pullback_eq_of_field p t).trans_le hdim
  exact ⟨hbar, Xbar.nilradical.subschemeι.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le.trans hbar⟩

/-- The arithmetic and geometric genus bound for proper curves over arbitrary fields follows
from the bound using normalization over algebraically closed fields on reduced schemes. -/
theorem curvePicardTorsion_bound_of_reduced_algClosed
    (hbound : ∀ (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}}
      (p : X ⟶ Spec (.of k)) [IsProper p] [IsReduced X]
      (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : k) ≠ 0 →
      letI : X.Over (Spec (.of k)) := ⟨p⟩
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
      letI : LocallyOfFinitePresentation p :=
        Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing p
      let N := smoothLocusNormalization p
      letI : N.Over (Spec (.of k)) := ⟨fromSmoothLocusNormalization p ≫ p⟩
      let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
      letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
      Module.Finite (ZMod ℓ) T ∧
        Module.finrank (ZMod ℓ) T ≤ Scheme.arithmeticGenus k X + Scheme.arithmeticGenus k N)
    {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]
    (hdim : topologicalKrullDim X ≤ 1) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
    letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
    Module.Finite (ZMod ℓ) T ∧
      Module.finrank (ZMod ℓ) T ≤ Scheme.arithmeticGenus k X + curveGeometricGenus p := by
  let L := AlgebraicClosure k
  let t := Spec.algebraMap k L
  let Xbar := pullback p t
  let q := pullback.snd p t
  let i := Xbar.nilradical.subschemeι
  let r := i ≫ q
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : Xbar.Over (Spec (.of L)) := ⟨q⟩
  letI : Xbar.nilradical.subscheme.Over (Spec (.of L)) := ⟨r⟩
  let T := AddSubgroup.torsionBy (Additive X.Pic) (ℓ : ℤ)
  let Tbar := AddSubgroup.torsionBy (Additive Xbar.Pic) (ℓ : ℤ)
  let Tred := AddSubgroup.torsionBy (Additive Xbar.nilradical.subscheme.Pic) (ℓ : ℤ)
  letI : Module (ZMod ℓ) T := AddSubgroup.torsionBy.zmodModule
  letI : Module (ZMod ℓ) Tbar := AddSubgroup.torsionBy.zmodModule
  letI : Module (ZMod ℓ) Tred := AddSubgroup.torsionBy.zmodModule
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsProper q := IsProper.pullback_snd p t
  haveI : IsProper r := inferInstanceAs (IsProper (i ≫ q))
  have hℓL : (ℓ : L) ≠ 0 := by
    simpa only [map_natCast, map_zero] using (algebraMap k L).injective.ne hℓ
  obtain ⟨hdbar, hdred⟩ := curve_torsion_field_reduction_dim p hdim
  obtain ⟨hfinred, hred⟩ := hbound L r hdred ℓ hℓL
  haveI : Module.Finite (ZMod ℓ) Tred := hfinred
  let f := (Scheme.Pic.mapHom (pullback.fst p t)).toAdditive
  let fT : T →+ Tbar := (f.comp T.subtype).codRestrict Tbar (fun x ↦ by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    change ℓ • f x.val = 0
    rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp x.property, map_zero])
  have hfT : Function.Injective fT := by
    intro a b hab
    apply Subtype.ext
    exact Langlands.AlgebraicGeometry.Picard.injective_pic_map_fieldExtension_of_isProper
      (K := L) p (congrArg Subtype.val hab)
  obtain ⟨e⟩ := Langlands.AlgebraicGeometry.Picard.nonempty_picardTorsion_addEquiv_reduction q ℓ hℓL
  let F : T →ₗ[ZMod ℓ] Tred := (e.toAddMonoidHom.comp fT).toZModLinearMap ℓ
  have hF : Function.Injective F := e.injective.comp hfT
  have hgenus := Langlands.AlgebraicGeometry.Modules.arithmeticGenus_le_of_isClosedImmersion q i hdbar
  have hbase : Scheme.arithmeticGenus L Xbar = Scheme.arithmeticGenus k X :=
    Scheme.arithmeticGenus_pullback L
  refine ⟨FiniteDimensional.of_injective F hF, (LinearMap.finrank_le_finrank_of_injective hF).trans ?_⟩
  exact hred.trans (Nat.add_le_add_right (hgenus.trans_eq hbase) _)

end Langlands.AbelianScheme
