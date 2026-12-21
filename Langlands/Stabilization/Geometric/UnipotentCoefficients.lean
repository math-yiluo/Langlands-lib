import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients

/-!
# Unipotent coefficients

J. Arthur, *A stable trace formula III. Proof of the main theorems* (2003), §2, pp. 15–16.
Arthur's unipotent objects are the elliptic objects of *A stable trace formula I*, §8, restricted
to elements with trivial semisimple part. For finite sets of places `V ⊆ S` this file defines
the unipotent index sets `Γ_unip(G,V,ζ)`, `Γ^E_unip(G,V,ζ)`, `Δ^E_unip(G,V,ζ)` and
`K^V_unip(G,S)`, `K^{V,E}_unip(G,S)`, `L^{V,E}_unip(G,S)`, the coefficients
`a^G_unip(α,S)`, `a^{G,E}_unip(α,S)`, `b^G_unip(β,S)`, and the linear forms (2.1)–(2.3).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u v w r v₁ w₁ r₁

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

/-! ### Unipotent index sets at `V` -/

namespace DistributionBasis

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} (D : DistributionBasis ζ V T)

/-- Arthur's set `Γ_unip(G,V,ζ)` (STF III, p. 15): the elements of `Γ_ell(G,V,ζ)` whose
semisimple part is trivial. -/
def ΓellUnip : Set D.Γ := D.Γell ∩ D.Γunip

/-- The elements of the extended endoscopic basis with trivial semisimple part: those whose
stable semisimple part contains the class of the identity. -/
def ΔEunip : Set D.ΔE :=
  {δ | ∃ c ∈ δ.1.val, Z.IsIdentityClass (Z.domain V) c.val}

end DistributionBasis

namespace CoefficientFamilies

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T} (C : CoefficientFamilies.{u,v,w,r} D)

/-- Arthur's set `Γ^E_unip(G,V,ζ)`: the elements of `Γ^E_ell(G,V,ζ)` with trivial semisimple
part. -/
def ΓEunip : Set D.Γ := C.ΓEell ∩ D.Γunip

/-- Arthur's set `Δ^E_unip(G,V,ζ)`: the elements of `Δ^E_ell(G,V,ζ)` with trivial semisimple
part. -/
def ΔEunip : Set D.ΔE := C.ΔEell ∩ D.ΔEunip

/-- Arthur's set `Δ_unip(G,V,ζ)`: the stable elements of `Δ^E_unip(G,V,ζ)`. -/
def Δunip : Set D.ΔE := C.Δell ∩ D.ΔEunip

end CoefficientFamilies

/-! ### Unramified classes and coefficients -/

namespace GlobalCentralTorus.UnramifiedProduct

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}

/-- Arthur's set `K^V_unip(G,S)`: the bounded classes `k` such that `γ × k` involves an element
of `Γ_unip(G,S,ζ)` for some `γ ∈ Γ(G^Z_V, ζ_V)`. -/
def unipotentClasses (P : UnramifiedProduct DV DS) : Set (Z.unramifiedClasses V S) :=
  {k | ∃ e : DV.Γ, ∃ d ∈ (P.pair e k).support, d ∈ DS.ΓellUnip}

namespace Indexed

variable {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

/-- Arthur's set `K^{V,E}_unip(G,S)`: the bounded classes `k` such that `γk` lies in
`Γ^E_unip(G,S,ζ)` for some `γ`. -/
def endoscopicUnipotentClasses : Set (Z.unramifiedClasses V S) :=
  {k | ∃ e : DV.Γ, I.product e k ∈ C.ΓEunip}

/-- Arthur's set `L^{V,E}_unip(G,S)`: the elements `ℓ` such that `δℓ` lies in
`Δ^E_unip(G,S,ζ)` for some `δ`. -/
def endoscopicStableUnipotentClasses : Set I.Stable :=
  {l | ∃ d : DV.ΔE, I.productE d l ∈ C.ΔEunip}

/-- The coefficient of (2.1): `a^G_unip(α,S) = Σ_{k ∈ K^V_unip(G,S)} a^G_ell(α × k) r^G(k)`. -/
def aUnipS (u : P.tests) (α : DV.Γ) : ℂ :=
  ∑ᶠ k ∈ P.unipotentClasses, C.aEll (I.product α k) * P.unramifiedOrbital u k

/-- The coefficient of (2.2):
`a^{G,E}_unip(α,S) = Σ_{k ∈ K^{V,E}_unip(G,S)} a^{G,E}_ell(α × k) r^G(k)`. -/
def aEndUnipS (u : P.tests) (α : DV.Γ) : ℂ :=
  ∑ᶠ k ∈ I.endoscopicUnipotentClasses C, C.aEndEll (I.product α k) * P.unramifiedOrbital u k

/-- The coefficient of (2.3), for quasisplit `G`:
`b^G_unip(β,S) = Σ_{ℓ ∈ L^{V,E}_unip(G,S)} b^G_ell(β × ℓ) r^G(ℓ)`. -/
def bUnipS (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (β : DV.ΔE) : ℂ :=
  ∑ᶠ l ∈ I.endoscopicStableUnipotentClasses C,
    C.bEll h (I.productE β l) * I.stableUnramifiedOrbital u l

/-- The linear form (2.1): `I_unip(f,S) = Σ_{α ∈ Γ_unip(G,V,ζ)} a^G_unip(α,S) f_G(α)`. -/
def unipotentForm (u : P.tests) (f : TV.space) : ℂ :=
  ∑ᶠ α ∈ DV.ΓellUnip, I.aUnipS C u α * DV.invariant α f

/-- The expansion (2.2):
`I^E_unip(f,S) = Σ_{α ∈ Γ^E_unip(G,V,ζ)} a^{G,E}_unip(α,S) f_G(α)`. The family `CV` provides
the extended elliptic set at `V`. -/
def endoscopicUnipotentForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV) (u : P.tests)
    (f : TV.space) : ℂ :=
  ∑ᶠ α ∈ CV.ΓEunip, I.aEndUnipS C u α * DV.invariant α f

/-- The expansion (2.3), for quasisplit `G`:
`S^G_unip(f,S) = Σ_{β ∈ Δ^E_unip(G,V,ζ)} b^G_unip(β,S) f^E_G(β)`. -/
def stableUnipotentForm (CV : CoefficientFamilies.{u,v₁,w₁,r₁} DV)
    (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (f : TV.space) : ℂ :=
  ∑ᶠ β ∈ CV.ΔEunip, I.bUnipS C h u β * DV.endoscopic β f

end Indexed

end GlobalCentralTorus.UnramifiedProduct

end Langlands.Stabilization.Geometric
