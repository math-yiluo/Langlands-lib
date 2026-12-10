import Langlands.Covering.CentralCoverStabilizerContinuity
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Global.CuspidalTestExpansion.StabilizerInvariance

/-!
# Left invariance of covering stabilizer integrals
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints EisensteinConstantTerm
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G P Q V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine V.X.left]
  (p : P ⟶ G) (q : Q ⟶ G) (iV : V ⟶ Q) [IsClosedImmersion (iV ≫ q).hom.hom.left]
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jV : AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iV ≫ q)) →* E}

local notation "A" => AdelicGroupPoints F G
local notation "j" => (iV ≫ q)
local notation "Vₐ" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range j)
local notation "wA" => innerAdelicPoint F G w
local notation "wR" => rationalInnerPoint F G w
local notation "Γ" => stabilizerRationalSubgroup F p j wA
local notation "ν" => stabilizerMeasure F p j wA

/-- The stabilizer integral with the lifted Weyl representative and radical. -/
def coverStabilizerIntegral (Φ : E → ℂ) (e : E) : ℂ :=
  ∫ x, coverStabilizerIntegrand p j σ jV w Φ e x ∂ν

variable (hV : LeviSubgroup.IsGeometricUnipotentRadical iV) (hjV : IsUnipotentLift π σ _ jV)
  (Φ : E → ℂ)
  (hΦP : ∀ a : rationalSubgroup F G, a.val ∈ rationalImage F p → ∀ e, Φ (σ a * e) = Φ e)

include hV hjV hΦP

set_option maxHeartbeats 1300000 in
/-- Right translation on the quotient proves left invariance under the
lifted adelic target radical. -/
theorem coverStabilizerIntegral_radical_mul (a : Vₐ) (e : E) :
    coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ (jV a * e) =
      coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ e := by
  let hc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Vₐ := hc.locallyCompactSpace
  let : PolishSpace Vₐ := hc.polishSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  let hΓ := isDiscrete_stabilizerRationalSubgroup F p j wA
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ hΓ
  let m := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j)
  let : (Measure.haar : Measure Vₐ).IsMulRightInvariant :=
    AdelicSubgroupPoints.haar_isMulRightInvariant_of_compactRationalQuotient F G (SubgroupFunctor.range j)
  let : m.IsMulLeftInvariant := by dsimp only [m, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  let : m.IsMulRightInvariant := by dsimp only [m, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  have hmp := LeftCosetSpace.measurePreserving_rightTranslate_discrete Γ hΓ m a
  have hcomp : coverStabilizerIntegrand p j σ jV w Φ (jV a * e) =
      coverStabilizerIntegrand p j σ jV w Φ e ∘ LeftCosetSpace.rightTranslate Γ a := by
    funext x
    refine Quotient.inductionOn x (fun y => ?_)
    change coverStabilizerIntegrand p j σ jV w Φ (jV a * e) (LeftCosetSpace.mk Γ y) =
      coverStabilizerIntegrand p j σ jV w Φ e (LeftCosetSpace.rightTranslate Γ a (LeftCosetSpace.mk Γ y))
    rw [LeftCosetSpace.rightTranslate_mk, coverStabilizerIntegrand_mk p j w hjV Φ hΦP,
      coverStabilizerIntegrand_mk p j w hjV Φ hΦP, map_mul]
    simp only [mul_assoc]
  unfold coverStabilizerIntegral
  rw [hcomp]
  exact hmp.integral_comp (LeftCosetSpace.rightTranslateHomeomorph Γ a).measurableEmbedding _

set_option maxHeartbeats 2000000 in
/-- Conjugation by a lifted rational element of the Bruhat stabilizer
preserves the measure on the radical quotient and the integral. -/
theorem coverStabilizerIntegral_rational_mul
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (x₀ : RationalGroupPoints F Q)
    (hx : wA⁻¹ * map F Q G q (rational F Q x₀) * wA ∈ rationalImage F p) (e : E) :
    let b := rationalImageLift q σ ⟨map F Q G q (rational F Q x₀), ⟨x₀, rfl⟩⟩
    coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ (b * e) =
      coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ e := by
  intro b
  let hc := AdelicSubgroupPoints.isClosed_adelicPoints_range F G j
  let : LocallyCompactSpace Vₐ := hc.locallyCompactSpace
  let : PolishSpace Vₐ := hc.polishSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range j)) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F j
      hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  let hΓ := isDiscrete_stabilizerRationalSubgroup F p j wA
  let : BorelSpace (LeftCosetSpace Γ) := LeftCosetSpace.discreteQuotientBorelSpace Γ hΓ
  let Γr := AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range j)
  let hΓr := AdelicSubgroupPoints.isDiscrete_rationalSubgroup F G (SubgroupFunctor.range j)
  let : Countable Γr := countable_rationalSubgroup _
  let m := AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range j)
  let : m.IsMulLeftInvariant := by dsimp only [m, AdelicSubgroupPoints.normalizedHaarMeasure]; infer_instance
  let α := conjAdelic q iV hV.1.isNormal (rational F Q x₀)
  have hαr : ∀ z, α z ∈ Γr ↔ z ∈ Γr := conjAdelic_mem_rationalSubgroup_iff q iV hV.1.isNormal x₀
  have hαm : MeasurePreserving α m m :=
    measurePreserving_of_preserves Γr (LeftCosetSpace.measurableSet_fundamentalDomain Γr hΓr)
      (LeftCosetSpace.fundamentalDomain_unique Γr hΓr) α hαr Measure.haar
      (haar_fundamentalDomain_ne_zero _) (haar_fundamentalDomain_ne_top _) _
  let δ := map F Q G q (rational F Q x₀)
  let δR : rationalSubgroup F G := ⟨δ, rationalImage_le_rationalSubgroup q ⟨x₀, rfl⟩⟩
  let d := wR⁻¹ * δR * wR
  have hd : d.val ∈ rationalImage F p := hx
  have hstab (z : Vₐ) : α z ∈ Γ ↔ z ∈ Γ := by
    rw [mem_stabilizerRationalSubgroup_iff, mem_stabilizerRationalSubgroup_iff, hαr z, conjAdelic_coe]
    have hprod : wA⁻¹ * (δ * z.val * δ⁻¹) * wA =
        d.val * (wA⁻¹ * z.val * wA) * d.val⁻¹ := by
      change wA⁻¹ * (δ * z.val * δ⁻¹) * wA =
        (wA⁻¹ * δ * wA) * (wA⁻¹ * z.val * wA) * (wA⁻¹ * δ * wA)⁻¹
      group
    rw [hprod, (rationalImage F p).mul_mem_cancel_right (inv_mem hd),
      (rationalImage F p).mul_mem_cancel_left hd]
  let τ := LeftCosetSpace.measurableEquivOfMulEquiv α Γ Γ hstab
  have hτ : MeasurePreserving τ ν ν :=
    LeftCosetSpace.measurePreserving_discreteQuotientMeasure α Γ Γ hstab hΓ hΓ m m hαm
  have hαproj (z : Vₐ) : (α z).val = (MulAut.conj (π b)).toMonoidHom z.val := by
    change (α z).val = π (σ δR) * z.val * (π (σ δR))⁻¹
    rw [conjAdelic_coe, hσ δR]
  have hαlift (z : Vₐ) : b * jV z * b⁻¹ = jV (α z) := by
    have hconj (r : (map F V G j).toMonoidHom.range) :
        (MulAut.conj (π b)).toMonoidHom r.val ∈ Vₐ := by
      rw [← hαproj r]
      exact (α r).property
    let : Smooth V.X.hom := hV.1.smooth
    have hl := coverUnipotentConjugation F G V j hV.1.isUnipotent inferInstance
      E π hπ Vₐ jV jV hjV.lift hjV.lift b hconj z
    exact hl.trans (congrArg jV (Subtype.ext (hαproj z).symm))
  have hcomp : coverStabilizerIntegrand p j σ jV w Φ (b * e) ∘ τ =
      coverStabilizerIntegrand p j σ jV w Φ e := by
    funext x
    refine Quotient.inductionOn x (fun z => ?_)
    change coverStabilizerIntegrand p j σ jV w Φ (b * e) (τ (LeftCosetSpace.mk Γ z)) =
      coverStabilizerIntegrand p j σ jV w Φ e (LeftCosetSpace.mk Γ z)
    rw [LeftCosetSpace.measurableEquivOfMulEquiv_mk,
      coverStabilizerIntegrand_mk p j w hjV Φ hΦP, coverStabilizerIntegrand_mk p j w hjV Φ hΦP, ← hαlift]
    have hprod : (σ wR)⁻¹ * (b * jV z * b⁻¹) * (b * e) =
        σ d * ((σ wR)⁻¹ * jV z * e) := by
      simp only [d, map_mul, map_inv, show σ δR = b from rfl]
      group
    rw [hprod, hΦP d hd]
  unfold coverStabilizerIntegral
  rw [← hcomp]
  exact (hτ.integral_comp τ.measurableEmbedding _).symm

/-- The stabilizer integral is invariant under the lift of the rational
subgroup that indexes the outer Bruhat cosets. -/
def CoverStabilizerInvarianceStatement (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ) : Prop :=
  have := hπ
  have := hσ
  have := hV
  have := hjV
  have := hΦP
  ∀ a : rationalSubgroup F G,
    a.val ∈ (rationalImage F q ⊓ (rationalImage F p).map (MulAut.conj wA).toMonoidHom) ⊔
      rationalImage F j →
    ∀ e : E, coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ (σ a * e) =
      coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ e

set_option maxHeartbeats 1500000 in
theorem coverStabilizerInvariance (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ) :
    CoverStabilizerInvarianceStatement p q iV w hV hjV Φ hΦP hπ hσ := by
  intro a ha e
  let R := rationalSubgroup F G
  let H : Subgroup A := {
    carrier := {x | (∀ hx : x ∈ R, ∀ y : E,
      coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ (σ ⟨x, hx⟩ * y) =
        coverStabilizerIntegral p q iV w (σ := σ) (jV := jV) Φ y) ∧ x ∈ R}
    one_mem' := ⟨fun _ y => by rw [show (⟨1, _⟩ : R) = 1 from rfl, map_one, one_mul], one_mem R⟩
    mul_mem' := by
      rintro x z ⟨hx, hxR⟩ ⟨hz, hzR⟩
      refine ⟨fun hxz y => ?_, mul_mem hxR hzR⟩
      rw [show (⟨x * z, hxz⟩ : R) = ⟨x, hxR⟩ * ⟨z, hzR⟩ from rfl, map_mul, mul_assoc,
        hx hxR, hz hzR]
    inv_mem' := by
      rintro x ⟨hx, hxR⟩
      refine ⟨fun hxi y => ?_, inv_mem hxR⟩
      have h := hx hxR (σ ⟨x⁻¹, hxi⟩ * y)
      rw [← mul_assoc, ← map_mul, show (⟨x, hxR⟩ : R) * ⟨x⁻¹, hxi⟩ = 1 from
        Subtype.ext (mul_inv_cancel _), map_one, one_mul] at h
      exact h.symm
  }
  have hleft : rationalImage F q ⊓ (rationalImage F p).map (MulAut.conj wA).toMonoidHom ≤ H := by
    rintro x ⟨⟨x₀, rfl⟩, hx⟩
    have hr := rationalImage_le_rationalSubgroup q (show map F Q G q (rational F Q x₀) ∈
      rationalImage F q from ⟨x₀, rfl⟩)
    exact ⟨fun _ y => coverStabilizerIntegral_rational_mul p q iV w hV hjV Φ hΦP hπ hσ x₀
      ((mem_map_conj_iff _ _ _).mp hx) y, hr⟩
  have hright : rationalImage F j ≤ H := by
    intro x hx
    let b : Vₐ := ⟨x, rationalImage_le_adelicPoints j hx⟩
    have hr := rationalImage_le_rationalSubgroup j hx
    refine ⟨fun hxr y => ?_, hr⟩
    rw [← show jV b = σ ⟨x, hxr⟩ from hjV.rational b hxr]
    exact coverStabilizerIntegral_radical_mul p q iV w hV hjV Φ hΦP b y
  exact ((sup_le hleft hright ha : a.val ∈ H).1 a.property e)

end Langlands.Covering.CentralCover
