import Langlands.Endoscopy.Rigid.IsocrystalFactor
import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.GroupScheme.Reductive.Semisimple

/-! # Statement: the normalized factors of rigid inner twists and of extended pure inner twists
("vs isocrystals", §4.2)

For an extended pure inner twist `(ψ, x_iso)` of a `p`-adic group with connected centre and the
rigid inner twist `(ψ, x_rig)`, `x_rig = x_iso ∘ (W → 𝓔)`, every value of the normalized factor
(4.4) = Kaletha 2016 (5.10) for a refined endoscopic element `ṡ` is a value of the normalized
factor (4.1) for an element `s` related to `ṡ` by (4.7). -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The comparison of normalized transfer factors of "vs isocrystals", §4.2 (the claim on
pp. 15–16): let `F` be a `p`-adic field, `W` the canonical extension and `iotaT` Kaletha's family
(Theorem 4.8 of Kaletha 2016), `𝓔` a distinguished extension realized as the push-out of `W`
along `f : W → 𝓔`, and `kappa` Kottwitz's family `X_*(S) → B(S)`. Let `G` be the group of
`XG = [Z → G]`, with connected centre `cG : C → G`, and `(H, 𝓗, ṡ, η)` a refined endoscopic datum
for `[Z → G]` (`IsRefinedEndoscopicDatum`), with `cH : C → H` the canonical embedding of the
centre of `G` into the centre of `H` (`IsCanonicalCenterEmbedding` and `GroupScheme.IsCentral`).
Let `s ∈ Z(Ĥ)^Γ` be related to `ṡ` by (4.7) (`IsIsocrystalImage`). Let
`(ψ, x_iso) : G → G'` be an extended pure inner twist and `t = (ψ, x_rig)` a rigid inner twist
realized by `Z` with `x_rig = x_iso ∘ f`. Then every value of the factor (5.10) of `t` and `ṡ` at
`(γ, δ')` (`IsRigidFactorValue'`) is a value of the factor (4.1) of `(ψ, x_iso)` and `s` at
`(γ, δ')` (`IsIsocrystalFactorValue`), for the same factor `Δ`. -/
def IsocrystalFactorComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K] [IsGalois F K]
    (W : UExtension F K), W.IsCanonical (Local.invariant F K) →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily (Local.invariant F K) W iotaT →
    ∀ (E : DExtension F K), E.IsDistinguished (Local.invariant F K) →
    ∀ (f : W.carrier →* E.carrier), IsPushoutMap W E f →
    ∀ (kappa : KottwitzTorusFamily E), IsKottwitzTorusFamily E kappa →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (sdot : ReductiveDualPlus hXH),
      IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ sdot →
      ∀ (C : CommGroupScheme (Spec (CommRingCat.of F))) (cG : C.toGrp ⟶ XG.G)
        (cH : C.toGrp ⟶ XH.G),
        IsSchemeTheoreticCenter cG → IsTorus C.toGrp → IsCanonicalCenterEmbedding dG dH ℓ cG cH →
        GroupScheme.IsCentral cH →
        ∀ s : ReductiveCenterDual hXH, IsGaloisFixedCenter s → IsIsocrystalImage hXH cH sdot s →
          ∀ (t : RigidInnerTwist W XG.G XG.z) (x : {z // IsBasicCocycle E cG z}),
            IsExtendedPureInnerTwist E cG t.iso x →
            (∀ w, t.cocycle.val.val w = x.val.val (f w)) →
            ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ)
              (gH : affinePoints XH.G (CommAlgCat.of F F))
              (δ' : t.target.affinePoints (CommAlgCat.of F F)) (v : ℂ),
              IsRigidFactorValue' iotaT hsurj XG hXG dG XH hXH dH ℓ sdot t Δ gH δ' v →
              IsIsocrystalFactorValue kappa XG.G cG dG XH.G hXH.reductive dH ℓ s t.iso x Δ gH δ' v

end Langlands.Endoscopy.Rigid
