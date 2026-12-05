import Langlands.Correspondence.Laumon.LocalFourierConcentrationOfComparison
import Langlands.Correspondence.Laumon.LocalFourierConcentrationReductionStatement
import Langlands.Correspondence.Laumon.LocalFourierInfinityZeroStalkComparison
import Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction
import Langlands.Correspondence.Laumon.ConstantFamilyFiniteSupport
import Langlands.Correspondence.Laumon.StationaryPhaseNearbyExchange
import Langlands.Correspondence.Laumon.EndTraitBoundary
import Langlands.Correspondence.Laumon.EndProjectiveStalk

/-!
# The global facts behind the concentration of the local Fourier transforms

For each phase, the global vanishing cycles at the image of the closed pair satisfy the
hypotheses of `isLocalFourierConcentrated_of_globalStalk`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Points

variable (k : Type u) [Field k]

/-- The image of a rational point of the chart at infinity in the strict special fibre lies over
the special point of the strict target trait. -/
theorem rationalStrictChartPoint_comp_infiniteFourierChartSpecialMap
    (x : Spec (.of k) ⟶ pullback (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
    (hx : x ≫ fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k) =
      endClosedPoint k) :
    rationalStrictChartPoint x hx ≫ infiniteFourierChartSpecialMap k =
      finiteFourierTargetPoint k := by
  apply pullback.hom_ext
  · simp only [infiniteFourierChartSpecialMap, finiteFourierTargetPoint, rationalStrictChartPoint,
      strictChartSpecialMap, strictChartMap, pullback.map, Category.assoc, pullback.lift_fst_assoc,
      pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_fst, hx]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id]
  · simp only [infiniteFourierChartSpecialMap, finiteFourierTargetPoint, rationalStrictChartPoint,
      strictChartSpecialMap, pullback.map, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The rational closed point of the end trait is its closed point. -/
theorem endClosedPoint_apply (y : Spec (.of k)) :
    endClosedPoint k y = IsLocalRing.closedPoint (endRing k) := by
  have := y.isPrime
  apply PrimeSpectrum.ext
  ext x
  change endResidue k x ∈ y.asIdeal ↔ x ∈ IsLocalRing.maximalIdeal (endRing k)
  rw [Ideal.eq_bot_of_prime y.asIdeal, Ideal.mem_bot, mem_maximalIdeal_endRing_iff,
    endResidue_apply]

/-- The image of the closed pair in the global chart lies over the closed point of the source end
trait in the source projective line. -/
theorem localFourierGlobalPoint_comp_sourceLine (φ : LocalFourierPhase) :
    localFourierGlobalPoint k φ ≫ pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      endClosedPoint k ≫ endTraitToProjectiveLine k φ.sourceEnd := by
  rw [localFourierGlobalPoint, Category.assoc, localFourierGlobalChartMap_comp_sourceLine,
    ← Category.assoc]
  exact congrArg (· ≫ endTraitToProjectiveLine k φ.sourceEnd) (pullback.lift_fst _ _ _)

/-- The point at infinity of the projective line is not in the affine chart. -/
theorem endProjectivePoint_infinity_notMem_affineChart :
    endProjectivePoint k .infinity ∉ (ProjectiveLine.affineChart (Spec (.of k))).opensRange := by
  have h : endProjectivePoint k .infinity ∈
      Set.range (ProjectiveLine.infinity (Spec (.of k))).base :=
    ⟨IsLocalRing.closedPoint k, (endProjectivePoint_infinity k).symm⟩
  rw [ProjectiveLine.range_infinity] at h
  exact h

/-- Composing an equation `x ≫ i ≫ p = r ≫ y` of schemes with a further morphism. -/
theorem comp_comp_comp_eq_comp_comp_of_eq {A B C D E S : Scheme.{u}} {x : A ⟶ B} {i : B ⟶ C} {p : C ⟶ D}
    {r : A ⟶ S} {y : S ⟶ D} (h : x ≫ i ≫ p = r ≫ y) (z : D ⟶ E) :
    x ≫ i ≫ p ≫ z = r ≫ y ≫ z := by
  rw [← Category.assoc i p z, ← Category.assoc x (i ≫ p) z, h, Category.assoc]

/-- The pointwise form of an equation of a four-fold composite followed by a further morphism. -/
theorem apply_comp_eq_of_comp_eq {A B C D E F : Scheme.{u}} (x : A ⟶ B) (i : B ⟶ C) (p : C ⟶ D)
    (q : D ⟶ E) (π : E ⟶ F) (h : A ⟶ F) (e : x ≫ i ≫ p ≫ q ≫ π = h) (w : A) :
    π ((x ≫ i ≫ p ≫ q) w) = h w := by
  rw [← e]
  simp only [Scheme.Hom.comp_apply]

/-- Two morphisms into `P` have disjoint images when, after a map `π : P ⟶ S`, the first factors
through an open immersion `a` whose image avoids the second. -/
theorem disjoint_range_of_comp_eq {U P W S A : Scheme.{u}} (j : U ⟶ P) (g : W ⟶ P) (π : P ⟶ S)
    (a : A ⟶ S) [IsOpenImmersion a] (c : U ⟶ A) (hj : j ≫ π = c ≫ a)
    (hg : ∀ w, π (g w) ∉ a.opensRange) : Disjoint (Set.range j.base) (Set.range g.base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
  apply hg w
  rw [hw]
  exact ⟨c u, by rw [← Scheme.Hom.comp_apply, ← hj, Scheme.Hom.comp_apply]⟩

/-- The image of the closed pair in the strict special fibre of the global chart lies over the
closed point of the source end trait in the source projective line. -/
theorem localFourierGlobalStrictPoint_comp_sourceLine (φ : LocalFourierPhase) :
    localFourierGlobalStrictPoint k φ ≫ (traitNearbyModel (endStrictRingHom k) (φ.globalChart k)).i ≫
        strictChartProjection (endStrictRingHom k) (φ.globalChart k) ≫
        pullback.fst (φ.globalProjection k) (φ.globalTargetMap k) ≫
        ProjectiveSpace.map (ULift.{u} (Fin 2)) (φ.globalTarget k).hom =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ endClosedPoint k ≫
        endTraitToProjectiveLine k φ.sourceEnd :=
  (comp_comp_comp_eq_comp_comp_of_eq (rationalStrictChartPoint_i_projection k (localFourierGlobalPoint k φ)
    (localFourierGlobalPoint_comp k φ)) _).trans
    (congrArg (Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) ≫ ·)
      (localFourierGlobalPoint_comp_sourceLine k φ))

/-- The source coordinate of the image of the closed pair of `(∞,0')` in the strict special fibre
of the finite chart is the point at infinity. -/
theorem localFourierGlobalStrictPoint_infinityZero_sourceLine (y : Spec (.of (strictResidueRing k))) :
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (LocalFourierPhase.globalTarget k .infinityZero).hom
      ((localFourierGlobalStrictPoint k .infinityZero ≫
        (traitNearbyModel (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero)).i ≫
        strictChartProjection (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero) ≫
        pullback.fst (LocalFourierPhase.globalProjection k .infinityZero)
          (LocalFourierPhase.globalTargetMap k .infinityZero)) y) =
      endProjectivePoint k .infinity := by
  refine (apply_comp_eq_of_comp_eq _ _ _ _ _ _
    (localFourierGlobalStrictPoint_comp_sourceLine k .infinityZero) y).trans ?_
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, endClosedPoint_apply]
  rfl

/-- The affine part `A × A'` of the compactification `D × A'` maps into the affine chart of the
source projective line. -/
theorem fourierProjectionCompactification_i_comp_sourceLine :
    (fourierProjectionCompactification k).i ≫
      ProjectiveSpace.map (ULift.{u} (Fin 2)) (LocalFourierPhase.globalTarget k .infinityZero).hom =
      ((fourierPlaneIsoRelativeLine k).hom ≫
        AffineSpace.map PUnit.{u + 1} (affineLine k ↘ Spec (.of k))) ≫
        ProjectiveLine.affineChart (Spec (.of k)) := by
  change ((fourierPlaneIsoRelativeLine k).hom ≫ ProjectiveLine.affineChart (affineLine k)) ≫
    ProjectiveSpace.map (ULift.{u} (Fin 2)) (affineLine k ↘ Spec (.of k)) = _
  simp only [Category.assoc]
  rw [(affineTraceChart_isPullback (affineLine k ↘ Spec (.of k))).w]

/-- The image of the closed pair of `(∞,0')` misses the affine part `A × A'` of the
compactification `D × A'`. -/
theorem disjoint_range_fourierProjectionCompactification_localFourierGlobalStrictPoint :
    Disjoint (Set.range (fourierProjectionCompactification k).i.base)
      (Set.range (localFourierGlobalStrictPoint k .infinityZero ≫
        (traitNearbyModel (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero)).i ≫
        strictChartProjection (endStrictRingHom k) (LocalFourierPhase.globalChart k .infinityZero) ≫
        pullback.fst (LocalFourierPhase.globalProjection k .infinityZero)
          (LocalFourierPhase.globalTargetMap k .infinityZero)).base) :=
  disjoint_range_of_comp_eq _ _ _ _ _ (fourierProjectionCompactification_i_comp_sourceLine k)
    fun w hw => endProjectivePoint_infinity_notMem_affineChart k
      (by rw [← localFourierGlobalStrictPoint_infinityZero_sourceLine k w]; exact hw)

end Points

section Global

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

/-- The global kernel of each phase is bounded constructible. -/
theorem boundedConstructible_localFourierGlobalKernel (φ : LocalFourierPhase)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (pullback (φ.globalProjection k) (φ.globalTargetMap k)))
      ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K) := by
  cases φ with
  | zeroInfinity =>
    exact boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
      ((boundedConstructible _).le_shift (1 : ℤ) _ ((extendedFourierKernel k ℓ ψ).obj K).property)
  | infinityZero =>
    exact boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
      ((boundedConstructible _).le_shift (1 : ℤ) _
        ((fourierKernelZeroExtension k ℓ ψ).obj K).property)
  | infinityInfinity =>
    exact boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
      ((boundedConstructible _).le_shift (1 : ℤ) _ ((extendedFourierKernel k ℓ ψ).obj K).property)

/-- The stalk of the global vanishing cycles at the image of the closed pair is bounded
constructible. -/
theorem boundedConstructible_localFourierGlobalStalk (φ : LocalFourierPhase)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
      (Spec (.of (strictResidueRing k))))
      (L((localFourierGlobalStrictPoint k φ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
        (localFourierGlobalVanishingCycles ℓ ψ φ K)) :=
  boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
    (boundedConstructible_chartVanishingCycles_padicAlgCl ℓ (Fact.out : ringChar k ≠ ℓ) _
      (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ _ _
        (boundedConstructible_localFourierGlobalKernel ℓ ψ φ K)))

set_option maxHeartbeats 400000 in
/-- **Continuity of the global stalk.** The continuity of the vanishing stalks on charts of
finite type gives a continuous action with a finite model on the degree `−1` stalk of the global
vanishing cycles at the image of the closed pair. The action of a compatible system on the
global chart is the given one, since the stalk of the special restriction of the global kernel
vanishes there. -/
theorem isContinuousFiniteModelStalk_localFourierGlobalStalk
    (hA : AdicNearbyVanishingStalkStatement.{u}) (φ : LocalFourierPhase)
    (Sg : VanishingCyclesMaps (endStrictRingHom k) (φ.globalChart k)) (hSg : Sg.IsSystem)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hB : IsZero (L((localFourierGlobalStrictPoint k φ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) (φ.globalChart k)).i)^*⟦
        Profinite.padicAlgClRingObj ℓ⟧).obj
        (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k) (φ.globalChart k)
          ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))))) :
    IsContinuousFiniteModelStalk ℓ
      (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ) (φ.globalChart k)
        (localFourierGlobalVanishingCycles ℓ ψ φ K) (localFourierGlobalStrictPoint k φ) (-1))
      (fun σ : Gal(endGenericClosure k/endField k) =>
        (DerivedCategory.homologyFunctor _ (-1)).map
          (localFourierGlobalStalkAction ℓ ψ φ Sg K σ)) := by
  obtain ⟨-, S', hS', -, hcont⟩ := hA k _ (φ.globalChart k)
  have h := hcont ℓ (Fact.out : ringChar k ≠ ℓ) (localFourierGlobalPoint k φ)
    (localFourierGlobalPoint_comp k φ) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)
    (boundedConstructible_localFourierGlobalKernel ℓ ψ φ K) (-1)
  have hact : ∀ σ : Gal(endGenericClosure k/endField k),
      rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (localFourierGlobalVanishingCycles ℓ ψ φ K)
          (S'.act (Profinite.padicAlgClRingObj ℓ) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))
          (localFourierGlobalPoint k φ) (localFourierGlobalPoint_comp k φ) σ =
        localFourierGlobalStalkAction ℓ ψ φ Sg K σ := fun σ =>
    rationalPointStalkAction_eq_of_isVanishingCyclesAction (Profinite.padicAlgClRingObj ℓ)
      ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K) (hS'.2.1.1 _ _) (hSg.2.1.1 _ _)
      (localFourierGlobalPoint k φ) (localFourierGlobalPoint_comp k φ) hB σ
  have hfun : (fun σ : Gal(endGenericClosure k/endField k) =>
      (DerivedCategory.homologyFunctor _ (-1)).map
        (rationalPointStalkAction (Profinite.padicAlgClRingObj ℓ)
          (localFourierGlobalVanishingCycles ℓ ψ φ K)
          (S'.act (Profinite.padicAlgClRingObj ℓ) ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K))
          (localFourierGlobalPoint k φ) (localFourierGlobalPoint_comp k φ) σ)) =
      fun σ => (DerivedCategory.homologyFunctor _ (-1)).map
        (localFourierGlobalStalkAction ℓ ψ φ Sg K σ) :=
    funext fun σ => congrArg _ (hact σ)
  rw [← hfun]
  congr_memo h

set_option maxHeartbeats 400000 in
/-- **The special restriction of the global kernel vanishes at the image of the closed pair.**
For the phases with target `∞'` the whole special restriction vanishes; for `(∞,0')` the kernel is
extended by zero from `A × A'`, which the point misses. -/
theorem isZero_localFourierGlobalKernel_specialStalk (φ : LocalFourierPhase)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    IsZero (L((localFourierGlobalStrictPoint k φ)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj
      (L(((traitNearbyModel (endStrictRingHom k) (φ.globalChart k)).i)^*⟦
        Profinite.padicAlgClRingObj ℓ⟧).obj
        (strictChartPullback (Profinite.padicAlgClRingObj ℓ) (endStrictRingHom k) (φ.globalChart k)
          ((localFourierGlobalKernelFunctor ℓ ψ φ).obj K)))) := by
  cases φ with
  | zeroInfinity =>
    exact (L((localFourierGlobalStrictPoint k .zeroInfinity)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧)).map_isZero (isZero_infiniteFourierChartKernel_special ℓ ψ K)
  | infinityInfinity =>
    exact (L((localFourierGlobalStrictPoint k .infinityInfinity)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧)).map_isZero (isZero_infiniteFourierChartKernel_special ℓ ψ K)
  | infinityZero =>
    exact (Langlands.ProEtale.isZero_leftDerivedUpperStar_obj_shift_openImmersionLowerShriek
      (Profinite.padicAlgClRingObj ℓ) (fourierProjectionCompactification k).i _
      (disjoint_range_fourierProjectionCompactification_localFourierGlobalStrictPoint k) _ 1).of_iso
      (L((localFourierGlobalStrictPoint k .infinityZero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        (L(((traitNearbyModel (endStrictRingHom k)
          (LocalFourierPhase.globalChart k .infinityZero)).i)^*⟦
            Profinite.padicAlgClRingObj ℓ⟧).mapIso
          ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) _ _).app _).symm) ≪≫
      L((localFourierGlobalStrictPoint k .infinityZero)^*⟦Profinite.padicAlgClRingObj ℓ⟧).mapIso
        ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) _ _).app _).symm ≪≫
      ((leftDerivedUpperStarComp (Profinite.padicAlgClRingObj ℓ) _ _).app _).symm)

/-- **Vanishing on the image of the punctured special fibre.** The image of the punctured special
fibre lies in `𝔾_m × s̄'` for the phases with target `∞'` and in `A × s̄'` for `(∞,0')`, where the
global vanishing cycles vanish. -/
theorem isZero_localFourierGlobalVanishingCycles_puncturedSpecial (φ : LocalFourierPhase)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hInf : IsZero (L(((infiniteFourierLisseSpecialOpen k (gmOpen k)).ι)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧).obj (infiniteFourierChartVanishingCycles ℓ ψ K)))
    (hFin : IsZero (L(((finiteFourierAffineSpecialOpen k (0 : k)).ι)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧).obj (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K))) :
    IsZero (L((localFourierPuncturedSpecial k ≫ localFourierGlobalSpecialMap k φ)^*⟦
      Profinite.padicAlgClRingObj ℓ⟧).obj (localFourierGlobalVanishingCycles ℓ ψ φ K)) := by
  cases φ with
  | zeroInfinity =>
    exact isZero_leftDerivedUpperStar_of_comp_eq _ _ _ _ _
      (localFourierPuncturedSpecial_comp_sourceLine' k .zeroInfinity) _ hInf
  | infinityInfinity =>
    exact isZero_leftDerivedUpperStar_of_comp_eq _ _ _ _ _
      (localFourierPuncturedSpecial_comp_sourceLine' k .infinityInfinity) _ hInf
  | infinityZero =>
    obtain ⟨h, hh⟩ := exists_localFourierPuncturedSpecial_comp_finiteAffine k
    exact isZero_leftDerivedUpperStar_of_comp_eq _ _ _ _ h hh _ hFin

/-- **Concentration of the global stalk in degree `−1`**, from the finite chart calculation and
the stationary phase at infinity. -/
theorem isZero_localFourierGlobalStalkCohomology (φ : LocalFourierPhase)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (hInf : ∀ x : Spec (.of (strictResidueRing k)) ⟶
        fourierChartSpecial (infiniteFourierProjection k) (infiniteFourierTargetTrait k),
      x ≫ infiniteFourierChartSpecialMap k = finiteFourierTargetPoint k →
      ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k))
        (infiniteFourierChartVanishingCycles ℓ ψ K) x n))
    (hFin : ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
        (fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k k (0 : k)))
        (finiteFourierChartVanishingCycles ℓ ψ (0 : k) K) (finiteFourierInfinityStrictPoint k (0 : k))
        n)) :
    ∀ n : ℤ, n ≠ -1 → IsZero (pointStalkCohomology (Profinite.padicAlgClRingObj ℓ)
      (φ.globalChart k) (localFourierGlobalVanishingCycles ℓ ψ φ K)
      (localFourierGlobalStrictPoint k φ) n) := by
  cases φ with
  | zeroInfinity =>
    exact hInf _ (rationalStrictChartPoint_comp_infiniteFourierChartSpecialMap k _ _)
  | infinityInfinity =>
    exact hInf _ (rationalStrictChartPoint_comp_infiniteFourierChartSpecialMap k _ _)
  | infinityZero =>
    rw [localFourierGlobalStrictPoint_infinityZero]
    exact hFin

end Global

end Langlands.Henniart.Laumon
