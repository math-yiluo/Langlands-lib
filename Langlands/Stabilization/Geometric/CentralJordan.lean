import Langlands.Stabilization.Geometric.UnipotentCoefficients
import Langlands.Stabilization.Geometric.CentralTranslates

/-!
# Central Jordan decomposition and the elliptic forms

J. Arthur, *A stable trace formula I. General expansions* (2002), (1.3), (8.8), (8.9), and
*A stable trace formula III. Proof of the main theorems* (2003), §2, pp. 16–18.

A basis element `γ` of `Γ(G^Z_V, ζ_V)` whose semisimple part is a central element `z` of
`Z(G)_{V,o}` has the Jordan decomposition `γ = zα` with `α` in the unipotent part of the basis,
and `f_G(zα) = (f_z)_G(α)`. The structure `DistributionBasis.CentralJordan` records these
translates for the invariant and the extended endoscopic basis. The section on elliptic forms
defines Arthur's endoscopic and stable elliptic linear forms `I^E_ell(f,S)` and `S^G_ell(f,S)`
by their expansions (8.8) and (8.9).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-! ### The central Jordan decomposition -/

namespace DistributionBasis

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- The central case of the Jordan decomposition (1.3) of STF I for the bases at `V`, with
the central elements taken in Arthur's group `Z(G)^-_{V,o} = Z(G)_{V,o} Z_V / Z_V`.

* `translate z α` is the basis element `zα` of `Γ(G^Z_V, ζ_V)` for `α` in the unipotent part
  `Γunip`; `invariant_translate` says `f_G(zα) = (f_z)_G(α)`, with `f_z` the translate
  `GlobalCentre.classTranslate`.
* `translateE z β` is the element `zβ` of the extended endoscopic basis for `β` in its unipotent
  part `ΔEunip`; `endoscopic_translateE` says `f^E_G(zβ) = (f_z)^E_G(β)`.
* `translate_injective`, `translateE_injective`: distinct pairs `(z, α)` give distinct
  elements. -/
structure CentralJordan (D : DistributionBasis ζ V T) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z V T.space) where
  translate : Q.BoundedQuotient Z V → D.Γ → D.Γ
  invariant_translate : ∀ (z : Q.BoundedQuotient Z V) (α : D.Γ) (f : T.space), α ∈ D.Γunip →
    D.invariant (translate z α) f = D.invariant α (Q.classTranslate T hT z f)
  translate_injective : ∀ (z z' : Q.BoundedQuotient Z V) (α α' : D.Γ), α ∈ D.Γunip →
    α' ∈ D.Γunip → translate z α = translate z' α' → z = z' ∧ α = α'
  translateE : Q.BoundedQuotient Z V → D.ΔE → D.ΔE
  endoscopic_translateE : ∀ (z : Q.BoundedQuotient Z V) (β : D.ΔE) (f : T.space),
    β ∈ D.ΔEunip →
    D.endoscopic (translateE z β) f = D.endoscopic β (Q.classTranslate T hT z f)
  translateE_injective : ∀ (z z' : Q.BoundedQuotient Z V) (β β' : D.ΔE), β ∈ D.ΔEunip →
    β' ∈ D.ΔEunip → translateE z β = translateE z' β' → z = z' ∧ β = β'

namespace CentralJordan

variable {D : DistributionBasis ζ V T} {Q : GlobalCentre G}
    {hT : Q.TranslationInvariant Z V T.space} (J : D.CentralJordan Q hT)

/-- `γ = zα` for some `z ∈ Z(G)^-_{V,o}` and some unipotent `α`: the semisimple part of `γ` is
the image of an element of `Z(G)_{V,o}`. -/
def IsCentral (e : D.Γ) : Prop :=
  ∃ z : Q.BoundedQuotient Z V, ∃ α ∈ D.Γunip, J.translate z α = e

/-- `δ = zβ` for some `z ∈ Z(G)^-_{V,o}` and some `β` in the unipotent part of the extended
endoscopic basis. -/
def IsCentralE (δ : D.ΔE) : Prop :=
  ∃ z : Q.BoundedQuotient Z V, ∃ β ∈ D.ΔEunip, J.translateE z β = δ

end CentralJordan

end DistributionBasis

/-! ### The elliptic forms (8.8) and (8.9) -/

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

/-- The expansion (8.8):
`I^E_ell(f,S) = Σ_{γ ∈ Γ^E_ell(G,V,ζ)} a^{G,E}_ell(γ,S) f_G(γ)`. The family `CV` provides the
extended elliptic set at `V`. -/
def endoscopicEllipticForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (u : P.tests)
    (f : TV.space) : ℂ :=
  ∑ᶠ e ∈ CV.ΓEell, I.aEndEllS C u e * DV.invariant e f

/-- The expansion (8.9), for quasisplit `G`:
`S^G_ell(f,S) = Σ_{δ ∈ Δ^E_ell(G,V,ζ)} b^G_ell(δ,S) f^E_G(δ)`. -/
def stableEllipticForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (f : TV.space) : ℂ :=
  ∑ᶠ δ ∈ CV.ΔEell, I.bEllS C h u δ * DV.endoscopic δ f

end GlobalCentralTorus.UnramifiedProduct.Indexed

end Langlands.Stabilization.Geometric
