import Langlands.Stabilization.Geometric.LocalMatchingProjection
import Langlands.Stabilization.Geometric.LocalValuationHeight
import Langlands.Stabilization.Geometric.LocalNormCharacter
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Rational.AffineCharacterFiniteGaloisDescent
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter

/-! # Height compatibility from a geometric norm diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted Ordinary.Spectral Plancherel Additive
open scoped Endoscopy.SimultaneousTransfer.PointInstances

namespace NormCharacter

open GaloisPointComparison
open Plancherel.TorusNormKernel (normCharacter normCharacter_eval)

variable {F : Type} [Field F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffine H.X.left]
  {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ)

local notation "K" => AlgebraicClosure F

omit [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] in
private theorem norm_power (ψ : rationalCharacters (baseChanged F K H)) :
    ∃ d : ℕ, 0 < d ∧ ∃ φ : rationalCharacters H, ∀ (x : rationalPoints H) (a : Fˣ),
      rationalCharacterEval ψ (rationalExtend F K H x) = Units.map (algebraMap F K).toMonoidHom a →
      a ^ d = rationalCharacterEval φ x := by
  obtain ⟨L, ψL, hL⟩ := AffineCharacterFiniteGalois.exists_finiteGalois_character H ψ
  refine ⟨Module.finrank F L, Module.finrank_pos, normCharacter ψL, ?_⟩
  intro x a ha
  have he : (rationalCharacterEval ψL (rationalExtend F L H x) : L) = algebraMap F L (a : F) := by
    apply (algebraMap L K).injective
    rw [hL, ha, ← IsScalarTower.algebraMap_apply F L K]
    rfl
  apply Units.ext
  rw [normCharacter_eval, he, Algebra.norm_algebraMap, Units.val_pow_eq_pow_val]

/-- After increasing the exponent one obtains a single rational target
character testing all pairs of rational matches. -/
theorem rational_power (χ : FixedCharacter α) :
    ∃ d : ℕ, 0 < d ∧ ∃ φ : rationalCharacters H,
      ∀ {δ₁ δ₂ : rationalPoints H} {g₁ g₂ : rationalPoints G},
        N.Related δ₁ g₁ → N.Related δ₂ g₂ →
        rationalCharacterEval χ.val (g₁ * g₂⁻¹) ^ d = rationalCharacterEval φ (δ₁ * δ₂⁻¹) := by
  let b := baseMap F K
  let χ' := rationalCharacters.baseChange b χ.val
  have hf : characterRestrict ((GroupScheme.baseChange b).mapIso α).hom χ' = χ' := by
    change characterRestrict ((GroupScheme.baseChange b).map α.hom)
      (rationalCharacters.baseChange b χ.val) = _
    rw [← rationalCharacters.baseChange_characterRestrict, χ.property]
  obtain ⟨p⟩ := matching_power N.chart N.weyl χ' hf
  obtain ⟨m, hm, φ, hφ⟩ := norm_power (H := H) p.ψ
  refine ⟨p.d * m, Nat.mul_pos p.pos hm, φ, ?_⟩
  intro δ₁ δ₂ g₁ g₂ h₁ h₂
  rw [pow_mul]
  apply hφ
  rw [map_pow, ← rationalCharacterEval_extend, map_mul (rationalExtend F K G),
    map_inv (rationalExtend F K G), map_mul (rationalExtend F K H), map_inv (rationalExtend F K H)]
  simp only [rationalExtend_eq_baseChangeBasePoint]
  exact (p.ratio N.chart hf h₁ h₂).symm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem valuation_eq {δ₁ δ₂ : rationalPoints H} {g₁ g₂ : rationalPoints G}
    (h₁ : N.Related δ₁ g₁) (h₂ : N.Related δ₂ g₂)
    (h : δ₁ * δ₂⁻¹ ∈ rationalCommonNormKernel H) (χ : FixedCharacter α) :
    (rationalCharacterValuation G g₁).toAdd χ.val =
      (rationalCharacterValuation G g₂).toAdd χ.val := by
  obtain ⟨d, hd, φ, he⟩ := rational_power N χ
  have hz := (mem_rationalCommonNormKernel_iff_valuation H _).mp h φ
  rw [rationalCharacterValuation_apply, ← he h₁ h₂, map_pow, toAdd_pow,
    nsmul_eq_mul, mul_eq_zero] at hz
  have hz' := hz.resolve_left (by exact_mod_cast hd.ne')
  rw [map_mul, map_inv, map_mul, map_inv, toAdd_mul, toAdd_inv, ← sub_eq_add_neg,
    sub_eq_zero] at hz'
  exact hz'

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Trivial rational norms on the ratio of the target points force equal
twisted heights on their matches. -/
theorem equal_height {δ₁ δ₂ : rationalPoints H} {g₁ g₂ : rationalPoints G}
    (h₁ : N.Related δ₁ g₁) (h₂ : N.Related δ₂ g₂)
    (h : δ₁ * δ₂⁻¹ ∈ rationalCommonNormKernel H) :
    (twistedHeight α).height g₁ = (twistedHeight α).height g₂ := by
  apply congrArg ((twistedHeight α).origin + ·)
  apply Subtype.ext
  funext χ
  change (localHeight G g₁).toAdd χ.val = (localHeight G g₂).toAdd χ.val
  rw [localHeight_apply, localHeight_apply, rationalNormLogarithm_eq_intValuation,
    rationalNormLogarithm_eq_intValuation, valuation_eq N h₁ h₂ h χ]

end NormCharacter

namespace TransferCentre

open AuxiliaryHeight

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {G : SourceCentre X} {C : SourceCentre M}
  {e : LocalWeightedDatum M (WeilAt F)} {P : StableFibres e.Y}

theorem sameHeight_of_valuation (H : AuxiliaryHeight e.Y (valuationLattice e.Y.H))
    (h : H.chart = projectedValuation e.Y) : SameHeight (e := e) H := by
  intro x y hxy
  refine NormCharacter.equal_height e.pair.N x.property.2.2 y.property.2.2 ?_
  unfold rowHeight at hxy
  rw [h] at hxy
  change e.Y.E.project x.val.1.val * (e.Y.E.project y.val.1.val)⁻¹ ∈
    (rationalCommonNormKernel e.Y.H : Set _)
  rw [← ordinaryChart_kernel e.Y.E.downstairs.isConnectedReductive]
  change (baseValuation e.Y).linear (ofMul
    (e.Y.E.project x.val.1.val * (e.Y.E.project y.val.1.val)⁻¹)) = 0
  rw [← div_eq_mul_inv, ofMul_div, map_sub, sub_eq_zero]
  exact add_left_cancel hxy

theorem sameHeight (P : StableFibres e.Y) (hθ : e.Y.θ = Iso.refl e.Y.H) :
    SameHeight (e := e) (valuationHeight P hθ) :=
  sameHeight_of_valuation _ rfl

variable (B : TransferCentre e C)

/-- The supplementary height projection for the valuation refinement of a
stable parameter space with untwisted target. -/
def valuationProjection (D : SourceHeight M) (n : TransferParameters e D.param P)
    (inc : SourceCentre.Inclusion G C L) (hθ : e.Y.θ = Iso.refl e.Y.H) :
    AuxiliaryProjection L G e (valuationHeight P hθ) B.full :=
  B.projection D (valuationTransfer n hθ) inc (sameHeight P hθ)

theorem valuationProjection_limits (D : SourceHeight M) (n : TransferParameters e D.param P)
    (inc : SourceCentre.Inclusion G C L) (hθ : e.Y.θ = Iso.refl e.Y.H)
    (lim : ∀ c, n.norm c ∈ closure (D.parameter.index '' L.L.regular) →
      (D.param.fibre (n.norm c)).Nonempty) :
    (B.valuationProjection D n inc hθ).transfer.OccupiedLimits L :=
  B.occupiedLimits (sameHeight P hθ) D (valuationTransfer n hθ) (fun c => lim c.val.1)

end TransferCentre

end Langlands.Stabilization.Geometric
