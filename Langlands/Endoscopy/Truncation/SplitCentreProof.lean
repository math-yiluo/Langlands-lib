import Langlands.Endoscopy.Truncation.SplitCentre
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.AdelicSplitCentreUnitaryCharacter
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurTruncationL2Reduction

/-! # Split-centre characters of truncation and weighted pullbacks -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  ArthurParabolicSpaces RationalPullback
open RestrictionSplitCentre (canonicalSubgroup_le_center map_mem_canonicalSubgroup)

section Sections

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => rationalSubgroup F G
local notation "A" => AdelicGroupPoints F G
local notation "Z" => RestrictionSplitCentre.canonicalSubgroup F G

/-- The two transformation laws on representatives. -/
theorem isSection_iff {χ : Z →* Circle} {f : A → ℂ} :
    IsSection χ f ↔ (∀ r ∈ Γ, ∀ x, f (r * x) = f x) ∧
      ∀ (z : Z) (x : A), f (z.val * x) = (χ z : ℂ) * f x := by
  constructor
  · rintro ⟨φ, rfl, hφ⟩
    exact ⟨fun r hr x => φ.property ⟨r, hr⟩ x, hφ⟩
  · rintro ⟨hr, hz⟩
    exact ⟨⟨f, fun r x => hr r.val r.property x⟩, rfl, hz⟩

/-- A scheme automorphism and its inverse preserve the canonical split centre. -/
theorem adelicPointsIso_mem_canonicalSubgroup_iff (e : G ≅ G) (x : A) :
    adelicPointsIso F e x ∈ Z ↔ x ∈ Z := by
  refine ⟨fun hx => ?_, fun hx => map_mem_canonicalSubgroup e hx⟩
  have h : (adelicPointsIso F e).symm (adelicPointsIso F e x) ∈ Z :=
    map_mem_canonicalSubgroup e.symm hx
  rwa [ContinuousMulEquiv.symm_apply_apply] at h

/-- The product character composed with the restriction of `b` to the split centre. -/
theorem existsUnique_carriedCharacter {b : A ≃ₜ* A} (hb : ∀ z : A, b z ∈ Z ↔ z ∈ Z)
    {ω : A →* Circle} (hω : Continuous ω) {χ : Z →* Circle} (hχ : Continuous χ) :
    ∃! χ' : Z →* Circle, Continuous χ' ∧ CarriesCharacter b ω χ χ' := by
  let β : Z →* Z := (b.toMulEquiv.toMonoidHom.comp (Z).subtype).codRestrict Z
    (fun z => (hb _).mpr z.property)
  have hβ : Continuous β := (b.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨((ω.comp (Z).subtype) * χ).comp β, ⟨?_, ?_⟩, ?_⟩
  · exact ((hω.comp continuous_subtype_val).mul hχ).comp hβ
  · intro z z' he
    have hz : β z = z' := Subtype.ext he
    change ω (β z).val * χ (β z) = _
    rw [hz]
  · intro ψ hψ
    exact MonoidHom.ext fun z => hψ.2 z (β z) rfl

/-- The argument automorphism acts on both the multiplier and the input character. -/
theorem isSection_weighted {b : A ≃ₜ* A} (hbΓ : ∀ r ∈ Γ, b r ∈ Γ)
    (hbZ : ∀ z : A, b z ∈ Z ↔ z ∈ Z) {ω : A →* Circle} (hω : ∀ r ∈ Γ, ω r = 1)
    {χ χ' : Z →* Circle} (hc : CarriesCharacter b ω χ χ') (a : A)
    {f : A → ℂ} (hf : IsSection χ f) : IsSection χ' (weighted b.toMulEquiv ω a f) := by
  obtain ⟨hr, hz⟩ := isSection_iff.mp hf
  apply isSection_iff.mpr
  constructor
  · intro r h x
    change (ω (b (r * x * a)) : ℂ) * f (b (r * x * a)) = (ω (b (x * a)) : ℂ) * f (b (x * a))
    rw [mul_assoc, map_mul, map_mul ω, hω _ (hbΓ r h), one_mul, hr _ (hbΓ r h)]
  · intro z x
    let w : Z := ⟨b z.val, (hbZ _).mpr z.property⟩
    change (ω (b (z.val * x * a)) : ℂ) * f (b (z.val * x * a)) =
      (χ' z : ℂ) * ((ω (b (x * a)) : ℂ) * f (b (x * a)))
    rw [mul_assoc, map_mul, map_mul ω, hc z w rfl, Circle.coe_mul, Circle.coe_mul]
    change (ω w.val : ℂ) * (ω (b (x * a)) : ℂ) * f (w.val * b (x * a)) = _
    rw [hz]
    ac_rfl

variable [IsAffineHom G.X.hom]

/-- Trivial central character is precisely scalar descent to the canonical quotient. -/
theorem isSection_one_iff_descends (f : A → ℂ) : IsSection 1 f ↔ Descends f := by
  rw [isSection_iff]
  simp only [MonoidHom.one_apply, Circle.coe_one, one_mul]
  constructor
  · rintro ⟨hr, hz⟩
    let : (Z).Normal := Subgroup.normal_of_le_center (canonicalSubgroup_le_center F G)
    have h : ∀ (g : ↥(Z ⊔ Γ)) (x : A), f (g.val * x) = f x := by
      rintro ⟨g, hg⟩ x
      obtain ⟨z, hZ, r, hΓ, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hg
      exact (congrArg f (mul_assoc z r x)).trans ((hz ⟨z, hZ⟩ _).trans (hr r hΓ x))
    refine ⟨LeftCosetSpace.lift (Z ⊔ Γ) f h, fun _ => rfl, ?_⟩
    intro g hg
    funext q
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective (Z ⊔ Γ) q
    exact hg x
  · rintro ⟨g, hg, _⟩
    have h (y : A) (hy : y ∈ Z ⊔ Γ) (x : A) : f (y * x) = f x :=
      (hg _).symm.trans ((congrArg g (LeftCosetSpace.mk_subgroup_mul (Z ⊔ Γ) ⟨y, hy⟩ x)).trans (hg x))
    exact ⟨fun r hr => h r (Subgroup.mem_sup_right hr),
      fun z => h z.val (Subgroup.mem_sup_left z.property)⟩

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "Λ₀" => truncation hG hi D hK hρ

/-- Central translation for the canonical subgroup, via the chosen split component of `G`. -/
theorem truncation_rightTranslate_canonical {z : A} (hz : z ∈ Z) (p : V T) (f : A → ℂ) (x : A) :
    Λ₀ p (fun g => f (g * z)) x = Λ₀ p f (x * z) := by
  have hs := RestrictionSplitCentre.isSplitComponent_canonicalComponent F G
  obtain ⟨j, hj, -, -⟩ := hs.exists_commFactor_of_isMaximalSplitTorus hi
  have hc : IsCentral (CommGroupScheme.groupHom j ≫ i) := by
    rw [hj]
    exact hs.1.2
  rw [RestrictionSplitCentre.canonicalSubgroup_eq_imageSubgroup] at hz
  obtain ⟨t, -, rfl⟩ := hz
  have h := truncation_rightTranslate_splitCentral hi hK hρ hG D j hs.1.1.1 hc t p f x
  dsimp only at h
  rw [hj] at h
  exact h

include hν in
/-- Truncation preserves every split-centre character, pointwise at every parameter. -/
theorem isSection_truncation {χ : Z →* Circle} {f : A → ℂ} (hf : IsSection χ f) (p : V T) :
    IsSection χ (Λ₀ p f) := by
  obtain ⟨hr, hz⟩ := isSection_iff.mp hf
  refine isSection_iff.mpr ⟨fun r h =>
    Idempotence.truncation_rational_mul hG hi hν D hK hρ p f hr h, ?_⟩
  intro z x
  have comm := Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G z.property)
  have he : (fun g => f (g * z.val)) = fun g => (χ z : ℂ) * f g := by
    funext g
    rw [comm g, hz]
  rw [← comm x, ← truncation_rightTranslate_canonical hG hi D hK hρ z.property, he,
    truncation_const_mul]

end Sections

/-- Split-centre descent and the characters of both orders of composition. -/
theorem splitCentre : SplitCentreStatement := by
  intro F _ _ G _ _ _ T i _ ν K hG hi hν D hK hρ e
  have hbZ := adelicPointsIso_mem_canonicalSubgroup_iff (F := F) e
  have hbΓ : ∀ r ∈ rationalSubgroup F G, adelicPointsIso F e r ∈ rationalSubgroup F G := by
    rintro _ ⟨r, rfl⟩
    exact rationalImage_le_rationalSubgroup e.hom ⟨r, rfl⟩
  refine ⟨hbZ, isSection_one_iff_descends, fun _ _ => isSection_truncation hG hi hν D hK hρ, ?_⟩
  intro ω hω hωc χ hχ
  refine ⟨existsUnique_carriedCharacter hbZ hωc hχ, ?_⟩
  intro χ' hc a f hf p
  have hw := isSection_weighted hbΓ hbZ hω hc a hf
  exact ⟨hw, isSection_truncation hG hi hν D hK hρ hw p,
    isSection_weighted hbΓ hbZ hω hc a (isSection_truncation hG hi hν D hK hρ hf p)⟩

end Langlands.Endoscopy.Truncation
