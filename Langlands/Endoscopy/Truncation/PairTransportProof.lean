import Langlands.Endoscopy.Truncation.PairTransport

/-! # Rational cosets and constant terms under a matched automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Truncation

open GroupScheme Global AdelicGroupPoints ArthurTruncation

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G

private theorem preserves_principal (e : G ≅ G) (x : A) :
    adelicPointsIso F e x ∈ Γ ↔ x ∈ Γ := by
  have h (d : G ≅ G) (y : A) (hy : y ∈ Γ) : adelicPointsIso F d y ∈ Γ := by
    obtain ⟨q, rfl⟩ := hy
    exact ⟨_, (map_rational d.hom q).symm⟩
  refine ⟨fun hx => ?_, h e x⟩
  have hx' : (adelicPointsIso F e).symm (adelicPointsIso F e x) ∈ Γ := h e.symm _ hx
  rwa [ContinuousMulEquiv.symm_apply_apply] at hx'

variable [IsAffineHom G.X.hom]

private theorem principal_mem_image {H : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ G) (q : RationalGroupPoints F G) :
    rational F G q ∈ rationalImage F p ↔
      q ∈ AdelicSubgroupPoints.rationalPoints F G (SubgroupFunctor.range p) := by
  rw [mem_rationalImage_iff]
  simp only [map_rational, (rational_injective F G).eq_iff]
  rfl

private theorem matched_cosets {H H' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine H'.X.left] (p : H ⟶ G) (p' : H' ⟶ G)
    [IsClosedImmersion p.hom.hom.left] [IsClosedImmersion p'.hom.hom.left]
    (e : G ≅ G) (hp : (SubgroupFunctor.range p').comap e.hom = SubgroupFunctor.range p) :
    ∃ c : ParabolicRationalCosets F p ≃ ParabolicRationalCosets F p',
      ∀ (δ δ' : Γ), δ'.val = adelicPointsIso F e δ.val →
        c (Quotient.mk _ δ) = Quotient.mk _ δ' := by
  have him (x : A) (hx : x ∈ Γ) :
      x ∈ rationalImage F p ↔ adelicPointsIso F e x ∈ rationalImage F p' := by
    obtain ⟨q, rfl⟩ := hx
    rw [adelicPointsIso_apply, map_rational, principal_mem_image, principal_mem_image, ← hp]
    rfl
  let b := adelicPointsIso F e
  let r : Γ ≃ Γ := b.toMulEquiv.toEquiv.subtypeEquiv fun x => (preserves_principal e x).symm
  have hrel (x y : Γ) : QuotientGroup.rightRel (parabolicRationalSubgroup F p) x y ↔
      QuotientGroup.rightRel (parabolicRationalSubgroup F p') (r x) (r y) := by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply,
      parabolicRationalSubgroup, parabolicRationalSubgroup, ← rationalImage_eq_map,
      ← rationalImage_eq_map]
    change y.val * x.val⁻¹ ∈ rationalImage F p ↔ b y.val * (b x.val)⁻¹ ∈ rationalImage F p'
    rw [← map_inv, ← map_mul]
    exact him _ ((Γ).mul_mem y.property ((Γ).inv_mem x.property))
  refine ⟨Quotient.congr r hrel, fun δ δ' hδ => ?_⟩
  exact congrArg (Quotient.mk (QuotientGroup.rightRel (parabolicRationalSubgroup F p')))
    (show r δ = δ' from Subtype.ext hδ.symm)

section Integrals

open AdelicSubgroupPoints

private def evalOnQuotient (V : SubgroupFunctor G) (φ : A → ℂ) (x : A)
    (q : AdelicSubgroupPoints.RationalQuotient F G V) : ℂ :=
  φ ((q.out : adelicPoints F G V).val * x)

omit [IsAffineHom G.X.hom] in
private theorem evalOnQuotient_mk (V : SubgroupFunctor G) (φ : A → ℂ)
    (hφ : ∀ g ∈ Γ, ∀ y, φ (g * y) = φ y) (x : A) (n : adelicPoints F G V) :
    evalOnQuotient V φ x (LeftCosetSpace.mk _ n) = φ (n.val * x) := by
  let f (m : adelicPoints F G V) := φ (m.val * x)
  have hf (a : AdelicSubgroupPoints.rationalSubgroup F G V) (m : adelicPoints F G V) :
      f (a.val * m) = f m := by
    obtain ⟨q, hq⟩ := a.property
    have ha : a.val.val ∈ Γ := ⟨q.val, congrArg Subtype.val hq⟩
    change φ ((a.val.val * m.val) * x) = φ (m.val * x)
    rw [mul_assoc, hφ _ ha]
  exact congrFun (RankinSelbergGlobal.Unfolding.out_eq_lift _ f hf) (LeftCosetSpace.mk _ n)

variable [LocallyOfFiniteType G.X.hom]

local notation "μ[" V "]" => normalizedRationalQuotientHaarMeasure F G V

private theorem matched_integrals (W V : SubgroupFunctor G) (e : G ≅ G)
    (hW : V.comap e.hom = W)
    [IsClosed (adelicPoints F G W : Set A)] [IsClosed (adelicPoints F G V : Set A)]
    [CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V)]
    (ω : A →* Circle) (hω : ∀ n ∈ adelicPoints F G V, ω n = 1)
    (φ : A → ℂ) (hφ : ∀ g ∈ Γ, ∀ y, φ (g * y) = φ y) (a x : A)
    (h : Integrable (evalOnQuotient V φ (adelicPointsIso F e (x * a))) μ[V]) :
    Integrable (evalOnQuotient W (weighted (adelicPointsIso F e).toMulEquiv ω a φ) x) μ[W] ∧
    (∫ q, evalOnQuotient W (weighted (adelicPointsIso F e).toMulEquiv ω a φ) x q ∂μ[W]) =
      (ω (adelicPointsIso F e (x * a)) : ℂ) *
        ∫ q, evalOnQuotient V φ (adelicPointsIso F e (x * a)) q ∂μ[V] := by
  subst W
  let b := adelicPointsIso F e
  let y := b (x * a)
  let c : ℂ := ω y
  have heq : evalOnQuotient (V.comap e.hom) (weighted b.toMulEquiv ω a φ) x =
      fun q => c * evalOnQuotient V φ y (rationalQuotientIso F e V q) := by
    funext q
    let n : adelicPoints F G (V.comap e.hom) := q.out
    have hq : rationalQuotientIso F e V q =
        LeftCosetSpace.mk _ (adelicSubgroupIso F e V n) :=
      congrArg (rationalQuotientIso F e V) (Quotient.out_eq q).symm
    rw [hq, evalOnQuotient_mk V φ hφ]
    change (ω (b (n.val * x * a)) : ℂ) * φ (b (n.val * x * a)) =
      c * φ (b n.val * y)
    have hn : b n.val ∈ adelicPoints F G V := (adelicSubgroupIso F e V n).property
    rw [mul_assoc, map_mul b, map_mul ω, hω _ hn, one_mul]
  rw [heq]
  refine ⟨((integrable_comp_rationalQuotientIso_iff F e V _).mpr h).const_mul c, ?_⟩
  rw [integral_const_mul, integral_comp_rationalQuotientIso]

end Integrals

open AdelicSubgroupPoints in
/-- A matched automorphism transports rational cosets and the weighted constant term
with the normalized measures on the two radical quotients. -/
theorem pairTransport : PairTransportStatement.{u} := by
  intro F _ _ G _ _ T i _ ν hG hi hν e
  refine ⟨preserves_principal e, ?_⟩
  intro J J' _ hJ' hmatch
  refine ⟨matched_cosets _ _ e hmatch.parabolic, ?_⟩
  intro ω _ _ hω φ hφ a x
  have hP : IsLocallyBoundedInvariant
      (parabolicRationalImage (F := F) (Standard.parabolicHom i ν J')) φ := by
    rw [parabolicRationalImage_eq_rationalImage]
    exact ⟨hφ.1, hφ.2.1, fun g hg => hφ.2.2 g (rationalImage_le_rationalSubgroup _ hg)⟩
  have htarget := hasConstantTerm_of_locallyBoundedInvariant hG hi hν hJ' hP
    (adelicPointsIso F e (x * a))
  let W := SubgroupFunctor.range (Standard.unipotentHom i ν J)
  let V := SubgroupFunctor.range (Standard.unipotentHom i ν J')
  let : IsClosed (adelicPoints F G W : Set (AdelicGroupPoints F G)) :=
    isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J)
  let : IsClosed (adelicPoints F G V : Set (AdelicGroupPoints F G)) :=
    isClosed_adelicPoints_range F G (Standard.unipotentHom i ν J')
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G V) := by
    have hV : V = standardUnipotent i ν J' := (Standard.isRepresentedBy_unipotentHom i ν J').2
    rw [hV]
    exact StandardConstantTerm.compactSpace_standardUnipotent F G i ν hG hi hν J' hJ'
  obtain ⟨hsource, heq⟩ := matched_integrals W V e hmatch.radical ω hω φ hφ.2.2 a x htarget
  exact ⟨hsource, htarget, heq⟩

end Langlands.Endoscopy.Truncation
