import Langlands.AbelianScheme.SemistablePicardIdentityTrivialLocus
import Langlands.AlgebraicGeometry.AlgebraicSpace.DiagonalEqualizer
import Langlands.AlgebraicGeometry.Morphisms.FppfLocalAtTarget
import Langlands.AlgebraicGeometry.SchemeFlatPropertyDescent

/-! # Closed equalizers on locally noetherian Picard charts -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.AlgebraicSpace (RepresentsEqualizer restrictPresheaf)
open Langlands.AlgebraicGeometry.Picard

private theorem closedImmersion_of_same_locus
    {E F T : Scheme.{u}} (p : E ⟶ T) [Mono p] (i : F ⟶ T) [IsClosedImmersion i]
    (h : ∀ ⦃W : Scheme.{u}⦄ (a : W ⟶ T),
      (∃ e : W ⟶ E, e ≫ p = a) ↔ ∃ z : W ⟶ F, z ≫ i = a) :
    IsClosedImmersion p := by
  obtain ⟨u, hu⟩ := (h i).mpr ⟨𝟙 F, Category.id_comp _⟩
  obtain ⟨v, hv⟩ := (h p).mp ⟨𝟙 E, Category.id_comp _⟩
  let e : F ≅ E :=
    ⟨u, v, (cancel_mono i).mp (by simp [Category.assoc, hv, hu]),
      (cancel_mono p).mp (by simp [Category.assoc, hu, hv])⟩
  have : IsIso u := e.isIso_hom
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) u p).mp
    (hu.symm ▸ (inferInstance : IsClosedImmersion i))

private theorem factors_pullback_snd_iff
    {E T V W : Scheme.{u}} (p : E ⟶ T) (ψ : V ⟶ T) (a : W ⟶ V) :
    (∃ c : W ⟶ pullback p ψ, c ≫ pullback.snd p ψ = a) ↔
      ∃ d : W ⟶ E, d ≫ p = a ≫ ψ := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c ≫ pullback.fst p ψ, by simp only [Category.assoc, pullback.condition]⟩
  · rintro ⟨d, hd⟩
    exact ⟨pullback.lift d a hd, pullback.lift_snd _ _ _⟩

/-- A scheme equalizer of relative Picard points over a locally noetherian
test is closed when their quotient has fibrewise identity class. -/
theorem semistablePicardIdentityClosedEqualizer {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of R)} (hf : IsSemistableCurve f)
    {A : Subfunctor (picardFunctor f).obj} (hA : IsPicardFibreIdentity f A)
    (hField : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Spec (.of R)),
      ∃ (Q : Over (Spec (.of K))), Smooth Q.hom ∧
        Nonempty (((restrictPresheaf t).obj (picardFunctor f).obj).RepresentableBy Q))
    {T E : Over (Spec (.of R))} [IsLocallyNoetherian T.left]
    (x y : (picardFunctorGrp f).obj (op T)) (hxy : x * y⁻¹ ∈ A.obj (op T))
    (p : E ⟶ T) [Mono p.left] (hp : RepresentsEqualizer p x y) :
    IsClosedImmersion p.left := by
  let δ := x * y⁻¹
  let J := Presheaf.imageSieve (toPicardFunctor f) δ
  have hJ : Sieve.overEquiv T J ∈ Scheme.fppfTopology T.left :=
    (GrothendieckTopology.mem_over_iff Scheme.fppfTopology J).mp
      (Presheaf.imageSieve_mem (Scheme.fppfTopology.over _) (toPicardFunctor f) δ)
  have : Scheme.fppfPrecoverage.{u}.HasIsos :=
    ⟨fun g _ => g.singleton_mem_fppfPrecoverage⟩
  have : Scheme.fppfPrecoverage.{u}.HasPullbacks :=
    inferInstanceAs (Precoverage.HasPullbacks
      (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)))
  obtain ⟨C, hC, hCJ⟩ :=
    (Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition).mp hJ
  have hlfp : ∀ ⦃W : Scheme.{u}⦄ (ψ : W ⟶ T.left), C ψ → LocallyOfFinitePresentation ψ := by
    obtain ⟨I, U, a, rfl⟩ := C.exists_eq_ofArrows
    rw [Scheme.fppfPrecoverage, Scheme.ofArrows_mem_precoverage_iff] at hC
    rintro _ _ ⟨i⟩
    exact (hC.2 i).2
  have := Langlands.AlgebraicGeometry.FppfLocal.isLocalAtTarget_fppfPrecoverage
    (@IsClosedImmersion.{u})
  refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd hC ?_
  intro W ψ _ hψ
  let U := Over.mk (ψ ≫ T.hom)
  let b : U ⟶ T := Over.homMk ψ
  have hb : J b := (Sieve.overEquiv_iff J ψ).mp (hCJ _ ψ hψ)
  change ∃ M : (pullback f U.hom).Pic,
    (toPicardFunctor f).app (op U) M = (picardFunctorGrp f).map b.op δ at hb
  obtain ⟨M, hM⟩ := hb
  let N : LineBundle (pullback f U.hom) :=
    ⟨(fromSkeleton _).obj M.val, (isLocallyFreeRankOne_iff_isInvertible _).mpr M.isInvertible⟩
  have hN : picardLineBundleClass f U N = (picardFunctorGrp f).map b.op δ := by
    have h : N.schemePic = M := Scheme.Pic.eq_iff_nonempty_iso.mpr ⟨N.schemePicIso⟩
    change (toPicardFunctor f).app (op U) N.schemePic = _
    rwa [h]
  have : LocallyOfFinitePresentation ψ := hlfp ψ hψ
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian ψ
  obtain ⟨Z, i, hi, hLoc⟩ := semistablePicardIdentityTrivialLocus hf hA hField U N
    (hN.symm ▸ A.map b.op hxy)
  let π := pullback.snd p.left ψ
  refine closedImmersion_of_same_locus π i fun {Y} a => ?_
  let d : Over.mk (a ≫ U.hom) ⟶ U := Over.homMk a
  have hFactor :
      (∃ j : Y ⟶ E.left, j ≫ p.left = a ≫ ψ) ↔
        ∃ j : Over.mk (a ≫ U.hom) ⟶ E, j ≫ p = d ≫ b := by
    constructor
    · rintro ⟨j, hj⟩
      have hw : j ≫ E.hom = a ≫ U.hom := by
        rw [← Over.w p, ← Category.assoc, hj, Category.assoc]
        rfl
      exact ⟨Over.homMk j hw, Over.OverMorphism.ext hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨j.left, congrArg Over.Hom.left hj⟩
  refine (factors_pullback_snd_iff p.left ψ a).trans (hFactor.trans ((hp (d ≫ b)).trans ?_))
  refine Iff.trans ?_ (hLoc a).symm
  change (picardFunctorGrp f).map (d ≫ b).op x = (picardFunctorGrp f).map (d ≫ b).op y ↔
    (picardFunctorGrp f).map d.op (picardLineBundleClass f U N) = 1
  rw [hN, ← Functor.map_comp_apply, ← op_comp]
  change _ ↔ (picardFunctorGrp f).map (d ≫ b).op (x * y⁻¹) = 1
  simp only [map_mul, map_inv, mul_inv_eq_one]

end Langlands.AbelianScheme
