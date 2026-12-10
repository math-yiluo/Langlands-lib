import Langlands.Global.StandardRadicalLeviProjection
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverGeometricUnfolding
import Langlands.Covering.CentralCoverPullbackRestriction
import Langlands.Global.AdelicLeviFibreConstantTerm

/-! # Constant terms on the Levi fibres of a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open StandardParabolicFamily

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) {P Q : StandardIndex F G fam.i fam.ν}
  {V : GroupScheme (Spec (CommRingCat.of F))} [IsAffine V.X.left] [LocallyOfFiniteType V.X.hom]
  (k : V ⟶ fam.M P) [IsClosedImmersion k.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)

local notation "M" => fam.M P
local notation "pM" => (fam.l P ≫ fam.p P)
local notation "jM" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F M G pM)
local notation "E₁" => CoverPullback π jM
local notation "aM" => coverPullbackToAmbient π jM
local notation "πM" => coverPullbackProjection π jM
local notation "σM" => coverPullbackRationalLift pM hσ
local notation "u[" J "]" => (fam.iU J ≫ fam.p J)
local notation "rad[" J "]" => SubgroupFunctor.range u[J]
local notation "A[" J "]" => adelicPoints F G rad[J]
local notation "B" => adelicPoints F M (SubgroupFunctor.range k)
local notation "X" => AdelicSubgroupPoints.RationalQuotient F G rad[Q]
local notation "Y" => AdelicSubgroupPoints.RationalQuotient F M (SubgroupFunctor.range k)
local notation "νX" => normalizedRationalQuotientHaarMeasure F G rad[Q]
local notation "νY" => normalizedRationalQuotientHaarMeasure F M (SubgroupFunctor.range k)

/-- For nested standard parabolics, the smaller parabolic's constant term on a
Levi fibre is the intrinsic period along the represented radical intersection. -/
def CoverLeviFibreConstantTermStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := ‹LocallyOfFiniteType V.X.hom›
  have := hπ
  Q ≤ P → SubgroupFunctor.range k = (rad[Q]).comap pM →
  IsUnipotent V → CompactSpace Y →
  ∀ (jP : A[P] →* E) (jQ : A[Q] →* E) (jV : B →* E₁),
    (∀ x, π (jP x) = x.val) → (∀ x, π (jQ x) = x.val) →
    IsUnipotentLift πM σM B jV →
    ∀ (f : E → ℂ) (t : E), Continuous f → IsLeftInvariantUnder jP.range f →
      let fiber := coverPullbackRestriction (π := π) pM t f
      IsLeftInvariantUnder (MonoidHom.range σM) fiber →
      ∀ m : E₁, coverSubgroupConstantTerm k jV fiber m =
        coverSubgroupConstantTerm u[Q] jQ f (aM m * t)

set_option maxHeartbeats 1000000 in
theorem coverLeviFibreConstantTerm :
    CoverLeviFibreConstantTermStatement fam k hπ hσ (Q := Q) := by
  intro hQP hk hV hY jP jQ jV hJP hJQ hJV f t hf hfP fiber hfM m
  let : IsClosed (A[Q] : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G u[Q]
  let : IsClosed (B : Set (AdelicGroupPoints F M)) := isClosed_adelicPoints_range F M k
  let : CompactSpace X := fam.compactSpace_radicalRationalQuotient Q
  let : CompactSpace Y := hY
  let : BorelSpace X := rationalQuotientBorelSpace F G rad[Q]
  let : BorelSpace Y := rationalQuotientBorelSpace F M (SubgroupFunctor.range k)
  let : Smooth (fam.U P).X.hom := (fam.isUnipotentRadical P).1.smooth
  let pToQ := AdelicSubgroupPoints.adelicInclusion F G (fam.radical_le_of_le hQP)
  have hP (x : A[P]) : jP x = jQ (pToQ x) := by
    have h := unipotentLift_eq_of_le hπ u[P] (fam.isUnipotentRadical P).1.isUnipotent
      (fam.radical_le_of_le hQP _) hJP hJQ
    exact DFunLike.congr_fun h x
  let vToQ : B →* A[Q] := ((jM).comp (B).subtype).codRestrict A[Q] fun v => by
    let b : AdelicGroupPoints F M := v.val
    have hb : b ∈ adelicPoints F M (SubgroupFunctor.range k) := v.property
    rw [hk] at hb
    exact hb
  have hVeq (v : B) : aM (jV v) = jQ (vToQ v) := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    have hpow := pow_surjective_adelicImage_of_isUnipotent k hV
      (inferInstance : LocallyOfFiniteType V.X.hom) (Nat.card π.ker) Nat.card_pos
    have heq : π.comp ((aM).comp jV) = π.comp (jQ.comp vToQ) := by
      apply MonoidHom.ext
      intro x
      change π (aM (jV x)) = π (jQ (vToQ x))
      rw [coverPullback_commutes, hJV.lift, hJQ]
      rfl
    exact DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hpow heq) v
  obtain ⟨r, hr, hprod⟩ := fam.exists_radicalLeviProjection k hQP hk
  have hr' : Function.Surjective (AdelicGroupPoints.map F (fam.U Q) V r) := hr _
  let e := radicalQuotientProjection u[Q] k r
  have hMeasure : MeasurePreserving e νX νY := measurePreserving_radicalQuotientProjection u[Q] k r hr'
  let g := coverConstantTermIntegrand k hJV hfM m
  have hFiber : Continuous fiber :=
    hf.comp ((continuous_coverPullbackToAmbient π jM).mul continuous_const)
  have hg : Continuous g := continuous_coverConstantTermIntegrand k hJV hfM hFiber m
  change (∫ y : Y, fiber (jV (Quotient.out y) * m) ∂νY) =
    ∫ x : X, f (jQ (Quotient.out x) * (aM m * t)) ∂νX
  calc
    _ = ∫ y : Y, g y ∂νY := integral_congr_ae
      (Filter.Eventually.of_forall fun y => congrArg g (Quotient.out_eq y))
    _ = ∫ x : X, g (e x) ∂νX := by
      rw [← hMeasure.map_eq]
      exact integral_map hMeasure.measurable.aemeasurable hg.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      obtain ⟨w, hw⟩ := adelicRangeMap_surjective F u[Q] (Quotient.out x)
      have hx : LeftCosetSpace.mk (AdelicSubgroupPoints.rationalSubgroup F G rad[Q])
          (adelicRangeMap F u[Q] w) = x := hw ▸ Quotient.out_eq x
      let v := adelicRangeMap F k (AdelicGroupPoints.map F (fam.U Q) V r w)
      have hgEq : g (e x) = fiber (jV v * m) := by
        rw [← hx]
        change g (radicalQuotientProjection u[Q] k r (LeftCosetSpace.mk _
          (adelicRangeMap F u[Q] w))) = _
        rw [radicalQuotientProjection_mk, adelicRangeProjection_apply]
        rfl
      obtain ⟨n, hn⟩ := hprod _ w
      let n' := adelicRangeMap F u[P] n
      have hDecomp : (Quotient.out x : A[Q]) = pToQ n' * vToQ v := by
        apply Subtype.ext
        rw [← hw]
        change AdelicGroupPoints.map F (fam.U Q) G u[Q] w =
          AdelicGroupPoints.map F (fam.U P) G u[P] n *
            AdelicGroupPoints.map F M G pM (AdelicGroupPoints.map F V M k
              (AdelicGroupPoints.map F (fam.U Q) V r w))
        have h : AdelicGroupPoints.map F (fam.U Q) G u[Q] w =
            AdelicGroupPoints.map F (fam.U P) G u[P] n *
              AdelicGroupPoints.map F (fam.U Q) G (r ≫ k ≫ pM) w := hn
        simpa only [map_comp_apply_of_hom] using h
      change g (e x) = f (jQ (Quotient.out x) * (aM m * t))
      rw [hgEq, hDecomp, map_mul, ← hP, ← hVeq]
      change f (aM (jV v * m) * t) = f ((jP n' * aM (jV v)) * (aM m * t))
      simp only [map_mul, mul_assoc]
      exact (hfP _ ⟨n', rfl⟩ _).symm

end Langlands.Covering.CentralCover
