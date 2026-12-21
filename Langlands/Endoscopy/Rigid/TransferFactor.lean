import Langlands.Endoscopy.Rigid.RefinedCenter
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup
import Langlands.Endoscopy.Rigid.InnerTwist
import Langlands.Endoscopy.Rigid.Pairing

/-! # Normalized transfer factors for rigid inner twists (Kaletha 2016, (5.1) and (5.10)) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u v

section Projection

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- `p : X_*(T_K) → π₁(H)` is the canonical projection for the maximal torus `j : T → H`: some
`g ∈ H(K)` conjugates `j(T_K)` onto the torus of the chosen presentation of `π₁(H)` through an
isomorphism `e`, and `p ν` is the class of `ν` transported by `e`. -/
def IsTorusProjection (hH : IsConnectedReductive H) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (j : T.toGrp ⟶ H) (p : Ylat F K T →ₗ[ℤ] fundamentalGroup F H K hH) : Prop :=
  ∃ (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj (chosenChoice F H hH).torus),
    (GroupScheme.baseChange (algebraBaseMap F K)).map j ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (chosenChoice F H hH).inclusion ∧
    ∀ ν, p ν = (chosenChoice F H hH).projection K (ν ≫ e.hom)

end Projection

section Transport

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- `ṡ_S ∈ [Ŝ̄]⁺` is the image of `ṡ ∈ Z(Ĥ̄)⁺` under the embedding `Z(Ĥ̄)⁺ → [Ŝ̄]⁺` dual to the
maximal torus `j̄ : S̄ → H̄` (Kaletha 2016, §5.3, p. 600): on `X_*(S̄)`, `ṡ_S` is `ṡ` composed with
the projection `X_*(S̄) → π₁(H̄) → π₁(H̄)/I π₁(H)`. -/
def IsTransportedRefinement {XH : ReductiveObject F} [IsAffineHom XH.Gbar.X.hom]
    (hXH : XH.IsValid K) (s : ReductiveDualPlus hXH) (XS : TorusObject F)
    (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS) : Prop :=
  ∃ p : Ylat F K XS.Sbar →ₗ[ℤ] fundamentalGroup F XH.Gbar K hXH.reductive_bar,
    IsTorusProjection hXH.reductive_bar jbar p ∧
    ∀ ν, sS (Multiplicative.ofAdd (YbarPlus.mk (K := K) XS.q ν)) =
      s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ (p ν)))

end Transport

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {W : UExtension F K}

/-- The two terms of Kaletha's normalized factor (5.1) at related elements `γ ∈ H(F)` and
`δ' ∈ G'(F)`, for the rigid inner twist `t = (ψ, z) : G → G'` realized by `Z` and the refined
endoscopic element `ṡ = s ∈ Z(Ĥ̄)⁺`: `a = Δ(γ, δ)` and `b = ⟨inv(δ, δ'), ṡ_{γ,δ}⟩`, for some
`δ ∈ G(F)` stably conjugate to `δ'` and related to `γ`. The data are:

* a maximal torus `iS : S → G` of an object `XS = [Z → S]` of `𝒯` (with `XS.Z ≅ Z` through `ζS`),
  a maximal torus `iH : S_H → H` and an admissible isomorphism `f : S_H → S`
  (`IsAdmissibleEmbedding`) carrying a point `δ_H` with `iH(δ_H) = γ` to `δ`;
* `κ : S(K) → G(K)_δ`, the map `iS` on `K`-points, an isomorphism onto the centralizer of `δ`;
* `c ∈ H¹(u → W, Z → S)` mapping to the invariant `inv(δ, δ')` of `d` under `κ`;
* `j̄ : S̄ → H̄` with `f ≫ q_S ≫ j̄ = iH ≫ q_H`, the isomorphism `S̄_H ≅ S̄` followed by the
  maximal torus of `H̄`, and `ṡ_S = ṡ_{γ,δ}` the image of `ṡ` (`IsTransportedRefinement`);
* `b = ⟨c, ṡ_S⟩` (`torusPairing` for the family `iotaT`). -/
def IsRigidFactorTerms (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t : RigidInnerTwist W XG.G XG.z)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (δ' : t.target.affinePoints (CommAlgCat.of F F))
    (a : ℂ) (b : ℂˣ) : Prop :=
  ∃ (δ : affinePoints XG.G (CommAlgCat.of F F)) (δK : RationalPoint K XG.G)
    (d : StableConjugate t δK)
    (XS : TorusObject F) (hXS : XS.IsValid K) (ζS : XS.Z ≅ XG.Z) (iS : XS.S.toGrp ⟶ XG.G)
    (TH : CommGroupScheme (Spec (CommRingCat.of F))) (iH : TH.toGrp ⟶ XH.G) (f : TH ⟶ XS.S)
    (δH : affinePoints TH.toGrp (CommAlgCat.of F F))
    (κ : affinePoints XS.S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (hκσ : ∀ (σ : K ≃ₐ[F] K) (x : affinePoints XS.S.toGrp (CommAlgCat.of F K)),
      κ (σ • x) = σ • κ x)
    (hκZ : ∀ x ∈ pointSubgroup K XS.z,
      κ x ∈ (pointSubgroup K XG.z).subgroupOf (pointCentralizer δK.val))
    (c : SchemeRigidH1 W XS.z) (jbar : XS.Sbar.toGrp ⟶ XH.Gbar) (sS : TorusDualPlus (K := K) XS),
    δK.val = XG.G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ ∧
    d.point = t.target.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ' ∧
    IsMaximalTorus iS ∧ IsMaximalTorus iH ∧ IsIso f ∧
    IsAdmissibleEmbedding dG dH ℓ iS iH f ∧
    XS.z ≫ iS = ζS.hom ≫ XG.z ∧
    affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = gH ∧
    affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F F)
      (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH) = δ ∧
    Function.Bijective κ ∧
    (∀ x, (κ x : XG.G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget XS.S.toGrp iS (CommAlgCat.of F K) x) ∧
    RigidH1.map W κ hκσ hκZ c = invariant hXG.central hsurj d ∧
    CommGroupScheme.groupHom (f ≫ XS.q) ≫ jbar = iH ≫ XH.q ∧
    IsTransportedRefinement hXH s XS jbar sS ∧
    a = Δ gH δ ∧ b = torusPairing iotaT XS hXS c sS

/-- `v` is a value of Kaletha's normalized factor (5.1) at `(γ, δ')`:
`v = Δ(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩⁻¹` for some choice of the data of `IsRigidFactorTerms`. -/
def IsRigidFactorValue (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t : RigidInnerTwist W XG.G XG.z)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (δ' : t.target.affinePoints (CommAlgCat.of F F))
    (v : ℂ) : Prop :=
  ∃ (a : ℂ) (b : ℂˣ), IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b ∧
    v = a * ((b⁻¹ : ℂˣ) : ℂ)

/-- `v` is a value of Kaletha's normalized factor (5.10) at `(γ, δ')`, for a factor `Δ'` of
the `Δ'` convention of Kottwitz–Shelstad (used with Whittaker normalizations):
`v = Δ'(γ, δ) · ⟨inv(δ, δ'), ṡ_{γ,δ}⟩` for some choice of the data of `IsRigidFactorTerms`. -/
def IsRigidFactorValue' (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH) (t : RigidInnerTwist W XG.G XG.z)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints XH.G (CommAlgCat.of F F)) (δ' : t.target.affinePoints (CommAlgCat.of F F))
    (v : ℂ) : Prop :=
  ∃ (a : ℂ) (b : ℂˣ), IsRigidFactorTerms iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' a b ∧
    v = a * (b : ℂ)

/-- The factor `Δ` of the quasi-split group `G` transforms under stable conjugacy by the rigid
pairing: every value of (5.1) for the trivial rigid inner twist `(id, 1)` at `(γ, δ₀)` is
`Δ(γ, δ₀)`, i.e. `Δ(γ, δ₀) = Δ(γ, δ) ⟨inv(δ, δ₀), ṡ_{γ,δ}⟩⁻¹` for stably conjugate `δ, δ₀`. This
is the identity of Langlands–Shelstad §3.4 used in the proof of Kaletha's Proposition 5.6, with
the Tate–Nakayama pairing replaced by the pairing of Corollary 5.4 (Theorem 4.8). -/
def IsRigidStableFactor (iotaT : TorusFamily W)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : ReductiveDualPlus hXH)
    (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ) :
    Prop :=
  ∀ (gH : affinePoints XH.G (CommAlgCat.of F F)) (δ₀ : affinePoints XG.G (CommAlgCat.of F F))
    (v : ℂ), IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s
      (RigidInnerTwist.trivial W XG.G XG.z) Δ gH δ₀ v → v = Δ gH δ₀

end Factor

end Langlands.Endoscopy.Rigid
