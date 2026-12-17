import Langlands.Ngo.Counting.LocalMassProof
import Langlands.Ngo.Counting.PicardPoints
import Langlands.Ngo.Nonstandard.StabilizerCoordinates
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Mass for the local Picard quotient and the volume of integral points -/

noncomputable section
open CategoryTheory AlgebraicGeometry MulAction MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

open Counting TwistedCoset GroupoidCardinality Endoscopy.ActionOrbital
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l

variable {k : Type i} [Field k] [ValuativeRel k]
  {J : CommGroupScheme (Spec (CommRingCat.of k))}
  (𝓙 : IntegralModel ↥𝒪[k] k J.toGrp)
  (Ω : Type i) [Field Ω] [ValuativeRel Ω] [Algebra k Ω] [ValuativeExtension k Ω]
  (ρ : Ω ≃ₐ[k] Ω)
  (hρ : ∀ z : Ω, ρ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω) ↔ z ∈ Set.range (algebraMap ↥𝒪[Ω] Ω))

local notation "R" => rationalPoints J.toGrp
local notation "TΩ" => rationalPoints (baseChanged k Ω J.toGrp)
local notation "NΩ" => IntegralModel.integralPoints (𝓙.baseChangeValued Ω)
local notation "ρJ" => rationalConjugate k Ω J.toGrp ρ

section Projection

variable {G : Type w} [Group G] (σ : G ≃* G) {Y : Type t} [MulAction G Y] {y : Y}
variable (c : rationalPoints (baseChanged k Ω J.toGrp) ≃* stabilizer G y)
variable (hc : ∀ a, (c (rationalConjugate k Ω J.toGrp ρ a)).val = σ (c a).val)

/-- The Picard quotient in coordinates of the stabilizer on the extended field. -/
def picardProjection : stabilizer G y →* PicardPoints 𝓙 Ω :=
  (picardClass 𝓙 Ω).comp c.symm.toMonoidHom

theorem picardProjection_surjective : Function.Surjective (picardProjection 𝓙 Ω c) :=
  (picardClass_surjective 𝓙 Ω).comp c.symm.surjective

theorem picardProjection_apply (a : TΩ) :
    picardProjection 𝓙 Ω c (c a) = picardClass 𝓙 Ω a := by
  change picardClass 𝓙 Ω (c.symm (c a)) = _
  rw [c.symm_apply_apply]

include hc in
theorem picardProjection_aut (a : stabilizer G y) :
    ∃ d : stabilizer G y, d.val = σ a.val ∧
      picardProjection 𝓙 Ω c d = picardAut 𝓙 Ω ρ hρ (picardProjection 𝓙 Ω c a) := by
  obtain ⟨b, rfl⟩ := c.surjective a
  exact ⟨c (ρJ b), hc b, by rw [picardProjection_apply, picardProjection_apply, picardAut_class]⟩

include hc in
theorem picardProjection_lang (hl : ∀ a ∈ NΩ, ∃ b ∈ NΩ, a * ρJ b = b)
    (a : stabilizer G y) (ha : a ∈ (picardProjection 𝓙 Ω c).ker) :
    ∃ d ∈ (picardProjection 𝓙 Ω c).ker, a.val * σ d.val = d.val := by
  obtain ⟨b, rfl⟩ := c.surjective a
  rw [MonoidHom.mem_ker, picardProjection_apply, picardClass_eq_one] at ha
  obtain ⟨d, hd, he⟩ := hl _ ha
  refine ⟨c d, ?_, ?_⟩
  · rw [MonoidHom.mem_ker, picardProjection_apply, picardClass_eq_one]
    exact hd
  · rw [← hc]
    exact congrArg Subtype.val ((c.map_mul b (ρJ d)).symm.trans (congrArg c he))

end Projection

variable [TopologicalSpace k] [IsNonarchimedeanLocalField k] [IsAffine J.X.left]

local instance : TopologicalSpace R := rationalPointTopology k J.X
local instance [LocallyOfFiniteType J.X.hom] : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp
local instance : MeasurableSpace R := borel _
local instance : BorelSpace R := ⟨rfl⟩

/-- Rational restriction recovers exactly the compact open of the supplied model. -/
theorem picardProjection_kernel {G : Type w} [Group G] (σ : G ≃* G)
    {Y : Type t} [MulAction G Y] {y : Y} (c : TΩ ≃* stabilizer G y)
    [TopologicalSpace (rational σ)] (e : R ≃ₜ* stabilizer (rational σ) y)
    (he : ∀ a, (c (rationalExtend k Ω J.toGrp a)).val = (e a).val.val) :
    let N := ((picardProjection 𝓙 Ω c).comp (includeStabilizer σ y)).ker
    ∃ ho : IsOpen (N : Set (stabilizer (rational σ) y)),
      IsCompact (N : Set (stabilizer (rational σ) y)) ∧ kernelAt e N ho = integralOpen 𝓙 := by
  intro N
  apply kernelAt_of_mem e _ _ (integralOpen_compact 𝓙)
  intro a
  have hd : includeStabilizer σ y (e a) = c (rationalExtend k Ω J.toGrp a) :=
    Subtype.ext (he a).symm
  rw [MonoidHom.comp_apply, hd, picardProjection_apply, picardClass_extend_eq_one]
  rfl

set_option maxHeartbeats 1600000 in
/-- Stable local mass for the actual quotient by the extended integral points.
The input `κ` and its transporter formula are the stabilizer conclusion of inertia transport. -/
theorem stableMass_picard [LocallyOfFiniteType J.X.hom] :
  ∀ (Γ : Type r) [Group Γ] [TopologicalSpace Γ] (B : Type u) [Group B]
    [MulDistribMulAction Γ B] (X : Type v) [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] (x : fixedPoints Γ X) [Finite (RationalClasses B x)]
    (_h : ∀ b : B, IsLocallyConstant (fun z : Γ => z • b)) (A : OrbitalFamily B x)
    (G : Type w) [Group G] (σ : G ≃* G) (Y : Type t) [MulAction G Y] (θ : Y ≃ Y),
    (∀ g y, θ (g • y) = σ g • θ y) →
    let F := ↥(fixedGroup Γ B)
    let Q := ↥(rational σ)
    ∀ [TopologicalSpace F] [IsTopologicalGroup F] [MeasurableSpace F] [BorelSpace F]
      [T2Space F] [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q]
      [BorelSpace Q] (E : F ≃ₜ* Q) (f : fixedPoints Γ X ≃ {y : Y // θ y = y}),
      (∀ a : F, ∀ p q : fixedPoints Γ X, a • p.val = q.val ↔ E a • (f p).val = (f q).val) →
      let y := (f x).val
      (∀ p : fixedPoints Γ X, p.val ∈ orbit B x.val ↔ (f p).val ∈ orbit G y) →
      ∀ (K : Subgroup F) (L : Subgroup G) (U : Set X) (V : Set Y)
        (hL : ∀ k ∈ L, σ k ∈ L), (∀ k ∈ L, ∃ a ∈ L, k * σ a = a) →
        (∀ k ∈ L, ∀ z ∈ V, k • z ∈ V) →
        (∀ a, E a ∈ integral σ L ↔ a ∈ K) →
        (∀ p : fixedPoints Γ X, (f p).val ∈ V ↔ p.val ∈ U) →
        ∀ (c : TΩ ≃* stabilizer G y), (∀ a, (c (ρJ a)).val = σ (c a).val) →
        (∀ a ∈ NΩ, ∃ b ∈ NΩ, a * ρJ b = b) →
        let P := PicardPoints 𝓙 Ω
        let s := picardAut 𝓙 Ω ρ hρ
        ∀ (M : Type l) [MulAction P M] (τ : M ≃ M) (he : ∀ a m, τ (a • m) = s a • τ m)
          [Finite (Skeleton (TwistedGroupoid s τ he))] (D : M ≃ ↥(locus L y V)),
        (∀ m, (D (τ m)).val = TwistedCoset.twist σ L hL 1 (D m).val) →
        (∀ a m, (D (picardClass 𝓙 Ω a • m)).val = (c a).val • (D m).val) →
        ∀ (e₀ : R ≃ₜ* stabilizer F x.val),
          (∀ a, (c (rationalExtend k Ω J.toGrp a)).val = (E (e₀ a).val).val) →
          ∀ (κ : stabilizer Q y →* isotropy B x), (∀ a, (κ a).val = (E.symm a.val).val) →
          (∀ (b : Transporter B x) (g : G), g • y = (f ⟨b.val • x.val, b.property⟩).val →
            ∀ (a : stabilizer Q y) (d : F), d.val = b.val * (κ a).val * b.val⁻¹ →
              (E d).val = g * a.val.val * g⁻¹) →
          ∀ (dg : Measure F) [dg.IsHaarMeasure] (dt : Measure R) [dt.IsHaarMeasure]
            (j : R →* isotropy B x), j = (toIsotropy B x).comp e₀.toMonoidHom →
            IsOpen (K : Set F) → IsCompact (K : Set F) → dg (K : Set F) = 1 →
            IsNormalized B x j dg dt A →
            ∃ hf : GroupoidCardinality.IsFinite (TwistedGroupoid s τ he),
              stableCard hf = (dt.real (𝓙.integralPoints : Set R) : ℂ) *
                stableOrbitalIntegral B x A (unitTest U) := by
  intro Γ _ _ B _ _ X _ _ _ x _ h A G _ σ Y _ θ hθ F Q _ _ _ _ _ _ _ _ _ E f hE y
    horbit K L U V hL hLang hV hK htest c hc hl P s M _ τ he _ D hD hact e₀ hco κ hκ ht
    dg _ dt _ j hj hKo hKc hvol hA
  have hcomm (a d : stabilizer G y) : Commute a d := by
    obtain ⟨a, rfl⟩ := c.surjective a
    obtain ⟨d, rfl⟩ := c.surjective d
    exact (Commute.all a d).map c
  let e := stabilizerCoordinates x y E (fun d => hE d x x) e₀
  obtain ⟨ho, hcompact, hker⟩ := picardProjection_kernel 𝓙 Ω σ c e hco
  have hconj := stabilizerCoordinates_conj x y E (fun d => hE d x x) e₀ κ hκ j hj
    (fun p => (f p).val) ht
  obtain ⟨hf, hsum⟩ := stableMass_of_localMass localMass Γ B X x h A G σ Y θ hθ E f hE horbit
    hcomm K L U V hL hLang hV hK htest P s (picardProjection 𝓙 Ω c)
    (picardProjection_surjective 𝓙 Ω c) (picardProjection_aut 𝓙 Ω ρ hρ σ c hc)
    (picardProjection_lang 𝓙 Ω ρ σ c hc hl) M τ he D hD (by
      intro a m
      obtain ⟨a, rfl⟩ := c.surjective a
      rw [picardProjection_apply]
      exact hact a m) R e dg dt j hKo hKc hvol ho hcompact hA hconj
  rw [hker] at hsum
  exact ⟨hf, hsum⟩

end Langlands.Ngo.Nonstandard
