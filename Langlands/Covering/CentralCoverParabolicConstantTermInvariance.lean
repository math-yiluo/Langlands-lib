import Langlands.Covering.CentralCoverConstantTermContinuity
import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.AdelicConstantTermTransitivity

/-! # Parabolic invariance of a covering constant term -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open Langlands.QuotientIntegration

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {p : P ⟶ G} (iU : U ⟶ P) (l : M ⟶ P) [IsClosedImmersion (iU ≫ p).hom.hom.left]
  (jU : parabolicUnipotentImage F p iU →* E) (hjU : IsUnipotentLift π σ _ jU)

local notation "rad" => (iU ≫ p)
local notation "V" => SubgroupFunctor.range rad
local notation "R" => adelicPoints F G V
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G V
local notation "Q" => AdelicSubgroupPoints.RationalQuotient F G V
local notation "ν" => normalizedRationalQuotientHaarMeasure F G V

/-- The lift on the represented unipotent radical used in the quotient integral. -/
def coverRepresentedRadicalLift : R →* E :=
  jU.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F p iU))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  [IsTopologicalGroup E] [IsClosedImmersion (iU ≫ p).hom.hom.left] in
include hjU in
theorem isUnipotentLift_coverRepresentedRadicalLift :
    IsUnipotentLift π σ R (coverRepresentedRadicalLift iU jU) :=
  ⟨hjU.continuous.comp (continuous_subtype_val.subtype_mk _), fun _ => hjU.lift _,
    fun _ hu => hjU.rational _ hu⟩

local notation "lift" => coverRepresentedRadicalLift iU jU

omit [IsTopologicalGroup E] in
include hπ hσ in
/-- Rational parabolic invariance passes through the radical constant term. -/
theorem coverSubgroupConstantTerm_rational_parabolic_mul
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    {jR : R →* E} (hj : IsUnipotentLift π σ R jR)
    {f : E → ℂ} (hf : ∀ b : AdelicGroupPoints.rationalSubgroup F G, b.val ∈ rationalImage F p →
      ∀ e, f (σ b * e) = f e)
    (b : AdelicGroupPoints.rationalSubgroup F G) (hb : b.val ∈ rationalImage F p) :
    ∀ x : E, coverSubgroupConstantTerm rad jR f (σ b * x) = coverSubgroupConstantTerm rad jR f x := by
  obtain ⟨r, hr'⟩ := hb
  have hr := hr'.symm
  let hG := hU.isGeometricUnipotentRadical
  let : CompactSpace Q := compactSpace_rationalQuotient_range_unipotent F rad hG.2.1 hG.2.2.1 hG.2.2.2.1
  let : IsClosed (R : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G rad
  let : BorelSpace Q := rationalQuotientBorelSpace F G V
  let c := EisensteinConstantTerm.conjAdelic p iU hU.1.isNormal (AdelicGroupPoints.rational F P r)
  have hc : ∀ u : R, c u ∈ ΓU ↔ u ∈ ΓU :=
    EisensteinConstantTerm.conjAdelic_mem_rationalSubgroup_iff p iU hU.1.isNormal r
  let C := quotientAutomorphism ΓU c hc
  have hC : MeasurePreserving C ν ν := measurePreserving_rationalQuotientAutomorphism F G V c hc
  let : Finite π.ker := hπ.finite_ker.to_subtype
  let : Smooth U.X.hom := hU.1.smooth
  have hPower : Function.Surjective (fun u : R => u ^ Nat.card π.ker) :=
    pow_surjective_adelicImage_of_isUnipotent rad hU.1.isUnipotent inferInstance _ Nat.card_pos
  let a := (MulAut.conj (σ b)).toMonoidHom.comp jR
  let d := MonoidHom.comp jR c.toMonoidHom
  have hProj : π.comp a = π.comp d := by
    apply MonoidHom.ext
    intro u
    change π (σ b * jR u * (σ b)⁻¹) = π (jR (c u))
    rw [map_mul, map_mul, map_inv, hj.lift, hj.lift, hσ, hr]
    rfl
  have hLift (u : R) : σ b * jR u * (σ b)⁻¹ = jR (c u) :=
    DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hPower hProj) u
  intro x
  have hRat (r₀ : ΓU) (u : R) (y : E) : f (jR (r₀.val * u) * y) = f (jR u * y) := by
    have hr₀ := rationalImage_comp_le iU p ((mem_rationalSubgroup_range_iff rad r₀.val).mp r₀.2)
    have hb' := rationalImage_le_rationalSubgroup p hr₀
    rw [map_mul, hj.rational _ hb', mul_assoc]
    exact hf _ hr₀ _
  let J (y : E) := LeftCosetSpace.lift ΓU (fun u : R => f (jR u * y)) (fun r₀ u => hRat r₀ u y)
  have hInt (y : E) : coverSubgroupConstantTerm rad jR f y = ∫ s : Q, J y s ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun s => congrArg (J y) (Quotient.out_eq s))
  have hComp : J (σ b * x) ∘ C = J x := by
    funext y
    obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective ΓU y
    change f (jR (c u) * (σ b * x)) = f (jR u * x)
    rw [← hLift u, show σ b * jR u * (σ b)⁻¹ * (σ b * x) = σ b * (jR u * x) by group]
    exact hf b ⟨r, hr'⟩ _
  rw [hInt, hInt]
  exact (hC.integral_comp C.measurableEmbedding (J (σ b * x))).symm.trans
    (congrArg (fun h : Q → ℂ => ∫ y, h y ∂ν) hComp)

/-- The constant term of a continuous rational-invariant function is invariant under the
lifted adelic radical and the lifted rational Levi. -/
def CoverParabolicConstantTermInvarianceStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  have := hπ
  have := hσ
  have := hjU
  LeviSubgroup.IsGeometricUnipotentRadical iU →
  ∀ (f : E → ℂ), Continuous f → IsLeftInvariantUnder σ.range f →
    IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU)
      (coverSubgroupConstantTerm rad lift f)

include hπ hσ hjU in
set_option maxHeartbeats 850000 in
/-- Invariance under the rational points of the parabolic suffices for
invariance of its constant term under the lifted radical and rational Levi. -/
theorem coverParabolicConstantTermInvariance_of_rationalParabolic
    (hU : LeviSubgroup.IsGeometricUnipotentRadical iU) (f : E → ℂ) (hf : Continuous f)
    (hRat : ∀ b : AdelicGroupPoints.rationalSubgroup F G, b.val ∈ rationalImage F p →
      ∀ e, f (σ b * e) = f e) :
    IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU)
      (coverSubgroupConstantTerm rad lift f) := by
  let g := coverSubgroupConstantTerm rad lift f
  let Fix : Subgroup E :=
    { carrier := {x | ∀ y, g (x * y) = g y}
      one_mem' := fun y => congrArg g (one_mul y)
      mul_mem' := by
        intro x y hx hy z
        rw [mul_assoc, hx, hy]
      inv_mem' := by
        intro x hx y
        have h := hx (x⁻¹ * y)
        rwa [mul_inv_cancel_left, eq_comm] at h }
  refine fun x hx => (show parabolicCoverSubgroup σ iU l jU ≤ Fix from ?_) hx
  apply sup_le
  · rintro _ ⟨u, rfl⟩
    change ∀ x, g (jU u * x) = g x
    let hj := isUnipotentLift_coverRepresentedRadicalLift iU jU hjU
    have hQ : CompactSpace Q := by
      let h := hU.isGeometricUnipotentRadical
      exact compactSpace_rationalQuotient_range_unipotent F rad h.2.1 h.2.2.1 h.2.2.2.1
    have hR (a : ΓU) (x : E) : f (lift a.val * x) = f x := by
      have ha := rationalImage_comp_le iU p ((mem_rationalSubgroup_range_iff rad a.val).mp a.property)
      rw [hj.rational a.val (rationalImage_le_rationalSubgroup p ha)]
      exact hRat _ ha _
    have hInv := (coverConstantTermContinuity F G U rad hQ E lift hj.continuous f hf hR).2
    let u' : R := ⟨u.val, by obtain ⟨v, hv⟩ := u.property; exact ⟨v, hv⟩⟩
    have hu : lift u' = jU u := congrArg jU (Subtype.ext rfl)
    rw [← hu]
    exact hInv u'
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r : RationalGroupPoints F M,
        AdelicGroupPoints.map F M G (l ≫ p) (AdelicGroupPoints.rational F M r) = b.val := hb
    let r' := M.affinePointsTarget l (CommAlgCat.of F F) r
    have hb' : b.val = AdelicGroupPoints.map F P G p (AdelicGroupPoints.rational F P r') := by
      rw [← hr, map_comp_apply_of_hom, map_rational l]
    exact coverSubgroupConstantTerm_rational_parabolic_mul hπ hσ iU hU
      (isUnipotentLift_coverRepresentedRadicalLift iU jU hjU)
      hRat b ⟨r', hb'.symm⟩

theorem coverParabolicConstantTermInvariance :
    CoverParabolicConstantTermInvarianceStatement hπ hσ iU l jU hjU := by
  intro hU f hf hRat
  exact coverParabolicConstantTermInvariance_of_rationalParabolic hπ hσ iU l jU hjU hU f hf
    (fun b _ => hRat _ ⟨b, rfl⟩)

end Langlands.Covering.CentralCover
