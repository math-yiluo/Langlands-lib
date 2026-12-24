import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.GroupScheme.CentralIsogeny.Basic

/-! # Statements: refined endoscopic data (Kaletha 2016, §5.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor

universe u v

/-- A refined endoscopic datum `(H, 𝓗, ṡ, η)` refining `D` gives an endoscopic datum with
`s ∈ Z(Ĥ)^Γ`: the cocycle `a` of `D` with `ad s (g, w) = (a(w) g, w)` on `𝓗` is trivial. -/
def RefinedCocycleStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (WF : Type v) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
    (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH),
    IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s → ∀ w, D.cocycle w = 1

/-- Every endoscopic datum `D` with `s ∈ Z(Ĥ)^Γ`, i.e. with trivial cocycle, comes from a refined
one (Kaletha 2016, §5.3): given the endoscopic group `H` of `D` with its splitting, dual torus
and canonical embedding of `Z`, some `ṡ ∈ Z(Ĥ̄)⁺` maps to `s`. The dual group `Ĝ` is a reductive
model, the Weil group has dense image in `Γ`, and `H → H̄` is a central isogeny, as the quotient
`H → H/Z` is (see `CenterImageSurjectiveStatement`). -/
def RefinementExistsStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (WF : Type v) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
    (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z),
    L.IsReductiveModel → DenseRange q → GroupScheme.IsCentralIsogeny XH.q →
    IsDualGroupData L.group dG q jG xG → IsEndoscopicGroup D dH q jH xH →
    IsCompatibleDualTori dG dH jG jH ℓ →
    IsCanonicalCenterEmbedding dG dH ℓ XG.z (ζ.hom ≫ XH.z) → (∀ w, D.cocycle w = 1) →
    ∃ s : ReductiveDualPlus hXH, IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s

/-- An isomorphism of refined endoscopic data is an isomorphism of the underlying endoscopic data
(Kaletha 2016, §5.3, p. 599): if `g` is an isomorphism from `(H, 𝓗, ṡ, η)` to `(H', 𝓗', ṡ', η')`,
then `g s g⁻¹` and `s'` agree modulo `Z(Ĥ')^{Γ,∘} · Z(Ĝ)`. -/
def RefinedIsomorphismStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (WF : Type v) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
    (D D' : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH)
    (XH' : ReductiveObject F) [IsAffineHom XH'.G.X.hom] [LocallyOfFiniteType XH'.G.X.hom]
    (hXH' : XH'.IsValid K) (dH' : GaloisPinningData F K XH'.G)
    (jH' : PinnedDualTorus dH' →* ComplexGL L.n)
    (xH' : dH'.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ' : cocharacterLattice dH'.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ' : XG.Z ≅ XH'.Z) (s' : ReductiveDualPlus hXH') (g : ComplexGL L.n),
    IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s →
    IsRefinedEndoscopicDatum D' q XG dG jG xG XH' hXH' dH' jH' xH' ℓ' ζ' s' →
    IsRefinedIsomorphism D D' XG hXH dH jH hXH' dH' jH' ζ ζ' s s' g →
    IsEndoscopicIsomorphism D D' hXH' dH' jH' g

end Langlands.Endoscopy.Rigid
