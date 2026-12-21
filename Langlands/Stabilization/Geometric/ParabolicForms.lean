import Langlands.Stabilization.Geometric.CoefficientFamilies

/-!
# The parabolic terms of the three geometric expansions

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §2, p. 18. For
`f ∈ 𝓗(G_V, ζ_V)` Arthur studies
`I_par(f) = Σ_{M ∈ 𝓛^0} |W^M_0| |W^G_0|⁻¹ Σ_{γ ∈ Γ(M,V,ζ)} a^M(γ) I_M(γ, f)`,
`I^E_par(f) = Σ_{M ∈ 𝓛^0} |W^M_0| |W^G_0|⁻¹ Σ_{γ ∈ Γ^E(M,V,ζ)} a^{M,E}(γ) I^E_M(γ, f)` and
`S^G_par(f) = Σ_{M ∈ 𝓛^0} |W^M_0| |W^G_0|⁻¹ Σ_{M' ∈ E_ell(M,V)} ι(M,M')
  Σ_{δ' ∈ Δ(M̃',V,ζ̃')} b^{M̃'}(δ') S^G_M(M', δ', f)`.
They are the terms of the geometric expansions of *A stable trace formula I*, §2 and §10, that
come from proper Levi subgroups. Here `𝓛^0` is the set of proper Levi subgroups of `G` containing
a fixed minimal Levi subgroup `M_0`, and `W^M_0` is the Weyl group of `(M, A_{M_0})`.

The structures below record, for each `M ∈ 𝓛^0`, the Levi subgroup with its central data, its
distribution basis and coefficient families at `V`, the order of `W^M_0`, and the linear forms
`I_M(γ, ·)` and `I^E_M(γ, ·)` on the test space of `G`. For each `M' ∈ E_ell(M,V)` they record
the auxiliary group `M̃'` with its data, the coefficient `ι(M,M')` and the linear forms
`S^G_M(M', δ', ·)`. The linear forms and Weyl group orders come from the invariant trace formula
and are recorded here as data. The coefficients `a^M`, `a^{M,E}` and `b^{M̃'}` are those of the
coefficient families (`CoefficientFamilies.a`, `CoefficientFamilies.aEnd`,
`CoefficientFamilies.stable`).
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}

open GeometricRange

/-- An elliptic endoscopic datum `M'` of a Levi subgroup `M`, through its auxiliary datum `M̃'`:
the quasi-split group `M̃'` with its central data and its stable coefficients at `V`, the
coefficient `ι(M,M')`, and the linear forms `f ↦ S^G_M(M', δ', f)` on the test space of `G`. -/
structure LeviEndoscopicTerm (TV : GeometricTests ζ V) where
  /-- The auxiliary group `M̃'`. -/
  aux : GlobalKGroup F
  quasiSplit : aux.toMultipleGroup.IsQuasiSplit
  /-- The central torus `C̃'` of `M̃'`. -/
  torus : GlobalCentralTorus aux
  /-- The central character `ζ̃'`. -/
  character : torus.Character
  tests : GeometricTests character V
  basis : DistributionBasis character V tests
  coefficients : CoefficientFamilies.{u,v,w,r} basis
  /-- The coefficient `ι(M, M')`. -/
  iota : ℚ
  /-- The linear forms `f ↦ S^G_M(M', δ', f)`, for `δ'` in the stable basis `Δ(M̃',V,ζ̃')`. -/
  stableWeighted : ↥basis.Δ → TV.space →ₗ[ℂ] ℂ

/-- A proper Levi subgroup `M ∈ 𝓛^0` with the data of its terms in the parabolic sums. -/
structure LeviTerm (TV : GeometricTests ζ V) where
  M : GlobalKGroup F
  embedding : GlobalLeviEmbedding M G
  /-- The central torus of `M`, identified with that of `G`. -/
  torus : GlobalCentralTorus M
  center : embedding.Center Z torus
  character : torus.Character
  respects : center.RespectsCharacter ζ character
  tests : GeometricTests character V
  basis : DistributionBasis character V tests
  coefficients : CoefficientFamilies.{u,v,w,r} basis
  /-- The order `|W^M_0|` of the Weyl group of `(M, A_{M_0})`. -/
  weylCard : ℕ
  /-- The linear forms `f ↦ I_M(γ, f)`. -/
  weighted : basis.Γ → TV.space →ₗ[ℂ] ℂ
  /-- The linear forms `f ↦ I^E_M(γ, f)`. -/
  endoscopicWeighted : basis.Γ → TV.space →ₗ[ℂ] ℂ
  /-- The set `E_ell(M,V)` of elliptic endoscopic data of `M`. -/
  Endo : Type
  [fintypeEndo : Fintype Endo]
  endo : Endo → LeviEndoscopicTerm.{u,v,w,r} TV

/-- The proper Levi subgroups `𝓛^0` with their terms, and the order `|W^G_0|`. -/
structure ParabolicTerms (TV : GeometricTests ζ V) where
  /-- The set `𝓛^0` of proper Levi subgroups containing `M_0`. -/
  Levi : Type
  [fintypeLevi : Fintype Levi]
  term : Levi → LeviTerm.{u,v,w,r} TV
  /-- The order `|W^G_0|` of the Weyl group of `(G, A_{M_0})`. -/
  weylCard : ℕ

namespace ParabolicTerms

attribute [instance] ParabolicTerms.fintypeLevi LeviTerm.fintypeEndo

variable {TV : GeometricTests ζ V} (P : ParabolicTerms.{u,v,w,r} TV)

/-- The Weyl ratio `|W^M_0| |W^G_0|⁻¹`. -/
def weylRatio (M : P.Levi) : ℂ := ((P.term M).weylCard : ℂ) / (P.weylCard : ℂ)

/-- The summand `a^M(γ) I_M(γ, f)`. -/
def invariantTerm (M : P.Levi) (f : TV.space) (γ : (P.term M).basis.Γ) : ℂ :=
  (P.term M).coefficients.a γ * (P.term M).weighted γ f

/-- The summand `a^{M,E}(γ) I^E_M(γ, f)`. -/
def endoscopicTerm (M : P.Levi) (f : TV.space) (γ : (P.term M).basis.Γ) : ℂ :=
  (P.term M).coefficients.aEnd γ * (P.term M).endoscopicWeighted γ f

/-- The summand `b^{M̃'}(δ') S^G_M(M', δ', f)`. -/
def stableTerm (M : P.Levi) (e : (P.term M).Endo) (f : TV.space)
    (δ : ↥((P.term M).endo e).basis.Δ) : ℂ :=
  ((P.term M).endo e).coefficients.stable orbital ((P.term M).endo e).quasiSplit δ *
    ((P.term M).endo e).stableWeighted δ f

/-- `I_par(f)` (STF III, p. 18). -/
def invariantPar (f : TV.space) : ℂ :=
  ∑ M, P.weylRatio M * ∑ᶠ γ, P.invariantTerm M f γ

/-- `I^E_par(f)` (STF III, p. 18). -/
def endoscopicPar (f : TV.space) : ℂ :=
  ∑ M, P.weylRatio M * ∑ᶠ γ, P.endoscopicTerm M f γ

/-- `S^G_par(f)` (STF III, p. 18). -/
def stablePar (f : TV.space) : ℂ :=
  ∑ M, P.weylRatio M * ∑ e, (((P.term M).endo e).iota : ℂ) * ∑ᶠ δ, P.stableTerm M e f δ

/-- Each of the inner sums defining the parabolic terms at `f` has finitely many nonzero terms
(STF I, §2 and §10). -/
def FiniteAt (f : TV.space) : Prop :=
  ∀ M, (Function.support (P.invariantTerm M f)).Finite ∧
    (Function.support (P.endoscopicTerm M f)).Finite ∧
    ∀ e, (Function.support (P.stableTerm M e f)).Finite

end ParabolicTerms

end Langlands.Stabilization.Geometric
