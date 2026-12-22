import Langlands.Endoscopy.TransferFactor.InvariantUniqueness
import Langlands.GroupScheme.Rational.SplitUnipotentProductPointCount

/-! # Proof that the value of `Δ_III₁` is unique

Two classes satisfying `IsInvariantClass` for the same `γ_G`, `γ_T` coincide when the centralizer
of `γ_T` in `G(K)` lies in `T(K)` (`isInvariantClass_unique`); the Tate–Nakayama pairing value of
a class is unique (`existsUnique_hasTorusValue`). Together they prove
`DeltaIIIOneValueEqStatement`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- The map `T_sc(K) → G_sc(K)` is injective: `T_sc` is the intersection of `G_sc` and `T`
over `G`, and `T → G` is a closed immersion, hence a monomorphism. -/
theorem scTorusPoints_injective : Function.Injective (scTorusPoints F K a) := by
  intro x y hxy
  have : IsClosedImmersion a.inclusion.hom.hom.left := a.isMaximal.2.1
  have : Mono a.inclusion.hom.hom := Over.mono_of_mono_left _
  apply (subgroupIntersectionPointsEquiv (a.covering ≫ a.derivedInclusion) a.inclusion _).injective
  apply Subtype.ext
  have h1 : x ≫ (subgroupIntersectionFst (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom =
      y ≫ (subgroupIntersectionFst (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom := hxy
  refine Prod.ext h1 ?_
  apply (cancel_mono a.inclusion.hom.hom).mp
  change x ≫ (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom ≫
      a.inclusion.hom.hom =
    y ≫ (subgroupIntersectionSnd (a.covering ≫ a.derivedInclusion) a.inclusion).hom.hom ≫
      a.inclusion.hom.hom
  rw [← (subgroupIntersection_isPullback _ _).w, ← Category.assoc, h1, Category.assoc]

/-- A point of `G_sc(K)` whose image in `G(K)` lies in `T(K)` is a point of `T_sc(K)`. -/
theorem exists_scTorusPoints_eq (g : affinePoints a.cover (CommAlgCat.of F K))
    (t : affinePoints a.torus.toGrp (CommAlgCat.of F K))
    (h : coverPoints F K a g = torusPoints F K a t) :
    ∃ s, scTorusPoints F K a s = g :=
  ⟨(subgroupIntersectionPointsEquiv (a.covering ≫ a.derivedInclusion) a.inclusion _).symm
      ⟨(g, t), h⟩,
    (subgroupIntersection_isPullback _ _).lift_fst _ _ _⟩

/-- The map `T_sc(K) → G_sc(K)` commutes with the action of `Aut(K/F)`. -/
theorem scTorusPoints_smul (σ : K ≃ₐ[F] K)
    (x : affinePoints a.scTorus.toGrp (CommAlgCat.of F K)) :
    scTorusPoints F K a (σ • x) = σ • scTorusPoints F K a x := by
  change (_ ≫ x) ≫ _ = _ ≫ x ≫ _
  rw [Category.assoc]

/-- When the centralizer of `γ_T` in `G(K)` lies in `T(K)`, the class `inv(γ_H, γ_G)` does not
depend on the conjugating element: two classes satisfying `IsInvariantClass` are equal. -/
theorem isInvariantClass_unique (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F)) (hreg : CentralizerLeTorus F K a γT)
    {c c' : TorusH1 F K a.scTorus} (hc : IsInvariantClass F K a γG γT c)
    (hc' : IsInvariantClass F K a γG γT c') : c = c' := by
  obtain ⟨z, hz, ⟨h, hconj, hzh⟩, rfl⟩ := hc
  obtain ⟨z', hz', ⟨h', hconj', hzh'⟩, rfl⟩ := hc'
  have hcomm : coverPoints F K a (h' * h⁻¹) *
        torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) =
      torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) *
        coverPoints F K a (h' * h⁻¹) := by
    calc coverPoints F K a (h' * h⁻¹) *
          torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT)
        = coverPoints F K a (h' * h⁻¹) * (coverPoints F K a h * GaloisPoint.extend F K G γG *
            (coverPoints F K a h)⁻¹) := by rw [hconj]
      _ = (coverPoints F K a h' * GaloisPoint.extend F K G γG * (coverPoints F K a h')⁻¹) *
            coverPoints F K a (h' * h⁻¹) := by
          simp only [map_mul, map_inv]
          group
      _ = torusPoints F K a (GaloisPoint.extend F K a.torus.toGrp γT) *
            coverPoints F K a (h' * h⁻¹) := by rw [hconj']
  obtain ⟨t0, ht0⟩ := hreg _ hcomm
  obtain ⟨s, hs⟩ := exists_scTorusPoints_eq F K a (h' * h⁻¹) t0 ht0.symm
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨s⁻¹, fun σ => ?_⟩
  apply scTorusPoints_injective F K a
  rw [hzh' σ, map_mul, map_mul, hzh σ, inv_inv, scTorusPoints_smul, map_inv, hs, smul_inv',
    smul_mul', smul_inv']
  group

/-- When the centralizer of `γ_T` in `G(K)` lies in `T(K)`, `Δ_III₁` has at most one value. -/
theorem isDeltaIIIOneValue_unique [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [IsSepClosure F K]
    (γG : affinePoints G (CommAlgCat.of F F))
    (γT : affinePoints a.torus.toGrp (CommAlgCat.of F F))
    (sT : Multiplicative (a.lattice K) →* ℂˣ) (hreg : CentralizerLeTorus F K a γT)
    {v v' : ℂˣ} (hv : IsDeltaIIIOneValue F K a γG γT sT v)
    (hv' : IsDeltaIIIOneValue F K a γG γT sT v') : v = v' := by
  obtain ⟨c, κ, hc, hκ, hval⟩ := hv
  obtain ⟨c', κ', hc', hκ', hval'⟩ := hv'
  have hκe : κ = κ' := Subtype.ext (hκ.trans hκ'.symm)
  subst hκe
  have hce := isInvariantClass_unique F K a γG γT hreg hc hc'
  subst hce
  exact inv_injective
    ((existsUnique_hasTorusValue F K a.scTorus a.scPreimage_isTorus κ c).unique hval hval')

/-- `DeltaIIIOneValueEqStatement`: the chosen value `deltaIIIOne` is a value, and values are
unique. -/
theorem deltaIIIOneValueEq : DeltaIIIOneValueEqStatement.{u} := by
  intro F K _ _ _ _ _ _ _ G a γG γT sT v hreg hv
  exact isDeltaIIIOneValue_unique F K a γG γT sT hreg
    (isDeltaIIIOneValue_deltaIIIOne F K a γG γT sT ⟨v, hv⟩) hv

end Langlands.Endoscopy.TransferFactor
