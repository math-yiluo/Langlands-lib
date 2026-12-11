import Langlands.AbelianScheme.RelativeFrobenius
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.CubicLaws
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationDoublingDivisionProof
import Langlands.AbelianVariety.FrobeniusLineBundle
import Langlands.AlgebraicGeometry.Picard.AffineMumfordTransport

/-! # The polarization multiplier of relative Frobenius -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

variable (P : Prerequisites.{u}) {S : Scheme.{u}} [QuasiSeparatedSpace S]
  {A B : AbelianScheme S} (WA : DualWitness A) (WB : DualWitness B)

/-- Dual pullback of a Mumford map is the Mumford map of the pulled-back line bundle. -/
theorem lineBundleMumford_dualPullback (g : A ⟶ B) (L : LineBundle B.X.left) :
    g ≫ lineBundleMumford P B WB L ≫ WA.map P WB g =
      lineBundleMumford P A WA ((LineBundle.pullback (hom g)).obj L) := by
  let N := (LineBundle.pullback (unitSection B)).obj L
  let M := (RigidifiedLineBundle.forget _).obj (normalizedBundle P B L)
  let LB := N.inverse
  let LM := M.inverse
  let evB := N.tensorInverseIso
  let evM := M.tensorInverseIso
  let evB' := pullbackUnitEvaluation g L LB evB
  let evM' := pullbackNormalizedEvaluation g P.preservation L LB evB LM evM evB'
  apply Grp.hom_ext
  change (groupHom g).hom.hom ≫ WB.parameterMap P (lineBundleMumford P B WB L) ≫
      dualSchemeMap homPicardZeroPullback g WA.hasDual WB.hasDual =
    WA.parameterMap P (lineBundleMumford P A WA ((LineBundle.pullback (hom g)).obj L))
  rw [lineBundleMumford_parameterMap_eq P B WB L LB evB LM evM,
    lineBundleMumford_parameterMap_eq P A WA _ LB evB'
      ((LineBundle.pullback (hom g)).obj LM) evM', eq_mumfordSchemeMapOfLineBundle_iff]
  exact RigidifiedLineBundle.nonempty_iso_of_forget_iso P.preservation
    ((relativeProjection A.X.hom).app A.X)
    (relativeSection_projection A.X.hom (unitSection A) (unitSection_comp A) A.X)
    (dualPullbackMumfordPoincareIso g WB.hasDual WA.hasDual _ ≪≫
      (LineBundle.pullback (mumfordProductMap g)).mapIso
        ((RigidifiedLineBundle.forget _).mapIso
          (mumfordSchemeMapOfLineBundlePullbackIso P.preservation B L LB evB LM evM
            P.square WB.hasDual) ≪≫
          eqToIso (mumfordFamilyOfLineBundle_forget P.preservation B L LB evB LM evM)) ≪≫
      mumfordBundlePullbackIso g P.preservation L LB LM ≪≫
      eqToIso (mumfordFamilyOfLineBundle_forget P.preservation A _ LB evB' _ evM').symm)

/-- The pullback identity with multiplier `p ^ m` for the `m`th relative Frobenius. -/
def DualWitness.RelativeFrobeniusPullbackMapStatement {S : Scheme.{u}}
    [QuasiSeparatedSpace S] [IsLocallyNoetherian S] {A : AbelianScheme S}
    (WA : DualWitness A) (P : Prerequisites.{u}) {p : ℕ} (hp : p.Prime)
    (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ) {φ : S ⟶ S}
    (hφ : φ = S.iterateFrobenius hp hS m) (W' : DualWitness ((baseChange φ).obj A))
    (μ : A ⟶ WA.dual P) : Prop :=
    relativeFrobenius hp hS m hφ A ≫ WA.pullbackMap P φ W' μ ≫
        WA.map P W' (relativeFrobenius hp hS m hφ A) = (p ^ m) • μ

variable [IsLocallyNoetherian S] {p : ℕ} (hp : p.Prime) (hS : (p : Γ(S, ⊤)) = 0)
  (m : ℕ) {φ : S ⟶ S} (hφ : φ = S.iterateFrobenius hp hS m)

/-- A polarization satisfies the relative Frobenius pullback identity. -/
theorem DualWitness.relativeFrobenius_pullbackMap (W' : DualWitness ((baseChange φ).obj A))
    {μ : A ⟶ WA.dual P} (hμ : WA.IsPolarization P μ) :
    WA.RelativeFrobeniusPullbackMapStatement P hp hS m hφ W' μ := by
  unfold RelativeFrobeniusPullbackMapStatement
  let f := relativeFrobenius hp hS m hφ A
  let L := cubicDiagonalBundle P WA μ
  let L' := (LineBundle.pullback (pullback.fst A.X.hom φ)).obj L
  let Ln : LineBundle A.X.left := ⟨tensorPow L.obj (p ^ m),
    tensorPow_isLocallyFreeRankOne _ L (p ^ m)⟩
  have he : Nonempty ((LineBundle.pullback (hom f)).obj L' ≅ Ln) := by
    obtain ⟨e⟩ := AbelianVariety.FrobeniusLineBundle.nonempty_pullback_iterateFrobenius_iso
      A.X.left hp (Scheme.IsOfCharacteristic.of_hom hS A.X.hom) m L
    exact ⟨LineBundle.pullbackCompEqIso (hom f) (pullback.fst A.X.hom φ)
      (relativeFrobenius_fst hp hS m hφ A) L ≪≫ ObjectProperty.isoMk _ e⟩
  have hline : lineBundleMumford P A WA ((LineBundle.pullback (hom f)).obj L') =
      lineBundleMumford P A WA Ln := by
    apply lineBundleMumford_eq_of_normalizedClass
    exact congrArg (normalizedBundleClass P A) (LineBundle.isoClass_eq_iff.mpr he)
  have hscale : WA.pullbackMap P φ W' (6 • μ) = 6 • WA.pullbackMap P φ W' μ := by
    unfold DualWitness.pullbackMap
    rw [Functor.map_nsmul, Preadditive.nsmul_comp]
  rw [lineBundleMumford_tensorPow] at hline
  rw [← lineBundleMumford_dualPullback P WA W' f L', ← lineBundleMumford_pullback P A WA L φ W',
    lineBundleMumford_cubicDiagonal P WA μ hμ, hscale] at hline
  apply nsmul_hom_injective (k := 6) (by decide)
  simpa only [f, Preadditive.comp_nsmul, Preadditive.nsmul_comp, smul_comm (p ^ m) (6 : ℕ)] using hline

end Langlands.AbelianScheme.PolarizedFiniteLevel
