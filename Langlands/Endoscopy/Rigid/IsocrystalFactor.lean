import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.IsocrystalTorus

/-! # Normalized transfer factors for extended pure inner twists ("vs isocrystals", §4)

Extended pure inner twists `(ψ, x_iso)`, the normalized factor (4.1) built from them, and the
part of the homomorphism (4.7) that relates refined endoscopic elements to the endoscopic elements
of the isocrystal formulation. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

section Twist

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] (E : DExtension F K)

/-- `(ψ, x) : G → G'` is an extended pure inner twist ("vs isocrystals", §4.1): `x` is a basic
cocycle of `𝓔` (`c : C → G` the centre) and `ψ⁻¹ ∘ σ_e(ψ) = Ad(x(e))` for every `e ∈ 𝓔` with
image `σ_e ∈ Γ`, i.e. the image of `x` in `Z¹(Γ, G_ad)` is `σ ↦ ψ⁻¹ σ(ψ)`. As for rigid inner
twists, the condition is imposed on `K`-points. -/
def IsExtendedPureInnerTwist {G G' : GroupScheme (Spec (CommRingCat.of F))}
    {C : CommGroupScheme (Spec (CommRingCat.of F))} (c : C.toGrp ⟶ G)
    (ψ : LocalGroupIso G G' (pointTest F K)) (x : {z // IsBasicCocycle E c z}) : Prop :=
  ∀ (e : E.carrier) (g : G.affinePoints (CommAlgCat.of F K)),
    (isoPoints ψ).symm (E.proj e • (isoPoints ψ) ((E.proj e)⁻¹ • g)) =
      x.val.val e * g * (x.val.val e)⁻¹

end Twist

section Factor

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
  {E : DExtension F K}

/-- The two terms of the normalized factor (4.1) of "vs isocrystals" at related elements
`γ ∈ H(F)` and `δ' ∈ G'(F)`, for the extended pure inner twist `(ψ, x)` and an element
`s ∈ Z(Ĥ)` (a character of `π₁(H)`): `a = Δ(γ, δ)` and `b = ⟨inv[x](δ, δ'), s_{γ,δ}⟩`, for some
`δ ∈ G(F)` stably conjugate to `δ'` and related to `γ`. The data are:

* `g ∈ G(K)` with `ψ(g δ g⁻¹) = δ'`;
* a maximal torus `iS : S → G`, a maximal torus `iH : S_H → H` and an admissible isomorphism
  `f : S_H → S` (`IsAdmissibleEmbedding`) carrying a point `δ_H` with `iH(δ_H) = γ` to `δ`;
* `κ : S(K) → G(K)_δ`, the map `iS` on `K`-points, an isomorphism onto the centralizer of `δ`;
* a basic cocycle `z_S` of `𝓔` in `S(K)` with `κ(z_S(e)) = g⁻¹ x(e) σ_e(g)`; its class in
  `B(S)` is `inv[x](δ, δ')`;
* `jS : S → H` with `f ≫ jS = iH` and its projection `p : X_*(S) → π₁(H)`
  (`IsTorusProjection`), so that `s_{γ,δ} ∈ Ŝ` is `s ∘ p`;
* `y ∈ X_*(S)` with `kappa_S(y) = inv[x](δ, δ')`, and `b = s(p(y))`: the pairing of `B(S)` with
  `Ŝ^Γ` is Kottwitz's isomorphism `X_*(S)_Γ → B(S)` followed by evaluation. -/
def IsIsocrystalFactorTerms (kappa : KottwitzTorusFamily E)
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {C : CommGroupScheme (Spec (CommRingCat.of F))} (c : C.toGrp ⟶ G)
    (dG : GaloisPinningData F K G)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (hH : IsConnectedReductive H) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : Multiplicative (fundamentalGroup F H K hH) →* ℂˣ)
    {G' : GroupScheme (Spec (CommRingCat.of F))} (ψ : LocalGroupIso G G' (pointTest F K))
    (x : {z // IsBasicCocycle E c z})
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints H (CommAlgCat.of F F)) (δ' : G'.affinePoints (CommAlgCat.of F F))
    (a : ℂ) (b : ℂˣ) : Prop :=
  ∃ (δ : affinePoints G (CommAlgCat.of F F)) (δK : RationalPoint K G)
    (g : G.affinePoints (CommAlgCat.of F K))
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (hS : IsTorus S.toGrp) (iS : S.toGrp ⟶ G)
    (TH : CommGroupScheme (Spec (CommRingCat.of F))) (iH : TH.toGrp ⟶ H) (f : TH ⟶ S)
    (δH : affinePoints TH.toGrp (CommAlgCat.of F F))
    (κ : affinePoints S.toGrp (CommAlgCat.of F K) →* ↥(pointCentralizer δK.val))
    (zS : {z // IsBasicCocycle E (𝟙 S.toGrp) z}) (jS : S.toGrp ⟶ H)
    (p : Ylat F K S →ₗ[ℤ] fundamentalGroup F H K hH) (y : Ylat F K S),
    δK.val = G.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ ∧
    isoPoints ψ (g * δK.val * g⁻¹) =
      G'.affinePointMap (CommAlgCat.ofHom (Algebra.ofId F K)) δ' ∧
    IsMaximalTorus iS ∧ IsMaximalTorus iH ∧ IsIso f ∧
    IsAdmissibleEmbedding dG dH ℓ iS iH f ∧
    affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = gH ∧
    affinePointsTarget S.toGrp iS (CommAlgCat.of F F)
      (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH) = δ ∧
    Function.Bijective κ ∧
    (∀ t, (κ t : G.affinePoints (CommAlgCat.of F K)) =
      affinePointsTarget S.toGrp iS (CommAlgCat.of F K) t) ∧
    (∀ e, (κ (zS.val.val e) : G.affinePoints (CommAlgCat.of F K)) =
      g⁻¹ * x.val.val e * E.proj e • g) ∧
    CommGroupScheme.groupHom f ≫ jS = iH ∧ IsTorusProjection hH jS p ∧
    kappa S hS y = BasicH1.mk E (𝟙 S.toGrp) zS ∧
    a = Δ gH δ ∧ b = s (Multiplicative.ofAdd (p y))

/-- `v` is a value of the normalized factor (4.1) of "vs isocrystals" at `(γ, δ')`:
`v = Δ'(γ, δ) · ⟨inv[x](δ, δ'), s_{γ,δ}⟩` for some choice of the data of
`IsIsocrystalFactorTerms`, with `Δ'` a factor in the convention `Δ'` of Kottwitz–Shelstad. -/
def IsIsocrystalFactorValue (kappa : KottwitzTorusFamily E)
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {C : CommGroupScheme (Spec (CommRingCat.of F))} (c : C.toGrp ⟶ G)
    (dG : GaloisPinningData F K G)
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (hH : IsConnectedReductive H) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (s : Multiplicative (fundamentalGroup F H K hH) →* ℂˣ)
    {G' : GroupScheme (Spec (CommRingCat.of F))} (ψ : LocalGroupIso G G' (pointTest F K))
    (x : {z // IsBasicCocycle E c z})
    (Δ : affinePoints H (CommAlgCat.of F F) → affinePoints G (CommAlgCat.of F F) → ℂ)
    (gH : affinePoints H (CommAlgCat.of F F)) (δ' : G'.affinePoints (CommAlgCat.of F F))
    (v : ℂ) : Prop :=
  ∃ (a : ℂ) (b : ℂˣ),
    IsIsocrystalFactorTerms kappa G c dG H hH dH ℓ s ψ x Δ gH δ' a b ∧ v = a * (b : ℂ)

end Factor

section Image

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- `s ∈ Z(Ĥ)` is the image of `ṡ ∈ Z(Ĥ̄)⁺` under the homomorphism (4.7) of "vs isocrystals",
`(a, (b_n)) ↦ a_der b_1 / N_{E/F}(b_{[E:F]})`, as far as the finite level `Z` of `H̄ = H/Z` sees
it. Dually, (4.7) sends `y ∈ π₁(H)` to `y - N^⋄(y)`, the norm `N^⋄ = [E : F]⁻¹ N_{E/F}` taken on
the part of `y` along the centre `cH : C → H` of `G` (Proposition 3.3 and its proof). The
condition is imposed through the maximal tori `iT : T → H` containing `C` (`cT ≫ iT = cH`), with
`T̄ = T/Z → H̄` and the projections `p`, `p̄` to `π₁(H)`, `π₁(H̄)`: for `y ∈ X_*(T)` whose Newton
point `N^⋄(y)` lies in `X_*(C) ⊗ ℚ` (`k N_{E/F}(y) = cT_*(μ)` with `k ≠ 0`, `E = K^N` splitting `T`)
and `ȳ = y - N^⋄(y) ∈ X_*(T̄)` (`[E : F] ȳ = q_*([E : F] y - N_{E/F}(y))`), `s(p(y)) = ṡ(p̄(ȳ))`.
These are the elements `y` of the invariants `inv[x](δ, δ') = kappa_T(y)` of basic cocycles. -/
def IsIsocrystalImage {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom]
    [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K)
    {C : CommGroupScheme (Spec (CommRingCat.of F))} (cH : C.toGrp ⟶ XH.G)
    (sdot : ReductiveDualPlus hXH) (s : ReductiveCenterDual hXH) : Prop :=
  ∀ (XT : TorusObject F) (ζT : XT.Z ≅ XH.Z) (iT : XT.S.toGrp ⟶ XH.G)
    (jbar : XT.Sbar.toGrp ⟶ XH.Gbar) (cT : C ⟶ XT.S)
    (p : Ylat F K XT.S →ₗ[ℤ] fundamentalGroup F XH.G K hXH.reductive)
    (pbar : Ylat F K XT.Sbar →ₗ[ℤ] fundamentalGroup F XH.Gbar K hXH.reductive_bar)
    (N : OpenNormalSubgroup (K ≃ₐ[F] K)) (y : Ylat F K XT.S) (ybar : Ylat F K XT.Sbar)
    (mu : Ylat F K C) (k : ℤ),
    XT.IsValid K → IsMaximalTorus iT → XT.z ≫ iT = ζT.hom ≫ XH.z →
    CommGroupScheme.groupHom XT.q ≫ jbar = iT ≫ XH.q →
    CommGroupScheme.groupHom cT ≫ iT = cH →
    IsTorusProjection hXH.reductive iT p → IsTorusProjection hXH.reductive_bar jbar pbar →
    SplitsAt XT.S N → k ≠ 0 → k • cocharacterNorm N y = latticeMap cT mu →
    ((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • ybar =
      latticeMap XT.q (((N : Subgroup (K ≃ₐ[F] K)).index : ℤ) • y - cocharacterNorm N y) →
    s (Multiplicative.ofAdd (p y)) =
      sdot (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ (pbar ybar)))

end Image

end Langlands.Endoscopy.Rigid
