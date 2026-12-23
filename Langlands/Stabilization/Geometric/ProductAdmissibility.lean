import Langlands.Stabilization.Geometric.InvariantLevel

/-!
# Admissibility of products at large sets of places

For a basis element `γ` on `V` and a bounded class `k` of `G^V_S`, Arthur treats the product
`γ × k` as a single basis element on `S` (J. Arthur, *A stable trace formula I. General
expansions* (2002), §2, p. 31, and §8, pp. 108–109). Its semisimple class is that of `γ` at the
places of `V`. The Weyl tuple at `V` then determines the global polynomial tested by
admissibility, so a single finite enlargement of `V` makes every product `γ × k` admissible,
whatever `k` is. `ProductAdmissibilityStatement` records this for the invariant indices
`Γ^E(G,V,ζ)`, for the proper Levi subgroups along the adjoint restrictions, and for the
extended endoscopic indices `Δ^E(G,V,ζ)` and the products `δ × ℓ`.
-/

noncomputable section

open Langlands.Global Filter

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace DistributionBasis

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V}

/-- The semisimple class attached to each invariant basis element has only finitely many Weyl
tuples. This holds when the adjoint characteristic polynomial is constant on each class. -/
def WeylFinite (D : DistributionBasis ζ V T) : Prop :=
  ∀ γ : D.Γ, (G.weylTuple V '' (D.semisimple γ).val).Finite

end DistributionBasis

namespace CoefficientCase.Enlargement

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

/-- The semisimple classes of the products restrict on `V` to those of their first factors.
Each point of the semisimple class of `γ × k` restricts on `V` to a point of the semisimple
class of `γ`. Each point of a semisimple class in the transfer row of `δ × ℓ` restricts to a
point of a semisimple class in the transfer row of `δ`. -/
def ProductSupport (Y : A.Enlargement S) : Prop :=
  (∀ γ k, ∀ x ∈ (Y.D.semisimple (Y.I.product γ k)).val,
    A.G.restrictPoints Y.P.subset x ∈ (A.D.semisimple γ).val) ∧
  ∀ δ l, ∀ x ∈ Y.D.semisimplePart (Y.I.productE δ l),
    A.G.restrictPoints Y.P.subset x ∈ A.D.semisimplePart δ

end CoefficientCase.Enlargement

/-- Admissibility of products for large `S` (STF I, §2, p. 31; §8, pp. 108–109; §10,
pp. 137–141). Let `L` be the proper Levi subgroups containing a minimal Levi subgroup and
`X S h` the data at every finite set `S ⊇ V`. Assume
* the restriction laws of each induction from a proper Levi subgroup (only the finiteness of
  the adjoint restrictions `γ ↦ γ_M` is used);
* finiteness of the Weyl tuples on the semisimple classes of the bases on `V` of `G` and of
  every proper Levi subgroup;
* for all sufficiently large `S`, the restriction property `ProductSupport` of the products
  for `G` and for every proper Levi subgroup.

Then for each `γ` in `Γ^E(G,V,ζ)` and all sufficiently large `S`, every product `γ × k` in
`Γ^E_ell(G,S,ζ)` is admissible, and so is every product `μ × k` in `Γ^E_ell(M,S,ζ)` with `μ`
occurring in the restriction `γ_M`. For each `δ` in `Δ^E(G,V,ζ)` and all sufficiently large
`S`, every product `δ × ℓ` in `Δ^E_ell(G,S,ζ)` is admissible. The threshold depends on the
element and not on `k` or `ℓ`. -/
def ProductAdmissibilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)
    (X : ∀ S, A.V ⊆ S → L.Level S),
    (∀ j, (L.levi j).RestrictionLaws) →
    A.D.WeylFinite → (∀ j, (L.levi j).M.D.WeylFinite) →
    (∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).full.ProductSupport ∧ ∀ j, ((X S h).sub j).ProductSupport) →
    (∀ γ ∈ L.ΓE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (∀ k, (X S h).full.I.product γ k ∈ (X S h).full.C.ΓEell →
        (X S h).full.D.admissibleΓ ((X S h).full.I.product γ k)) ∧
      ∀ j μ, (L.levi j).resΓ γ μ ≠ 0 → ∀ k,
        ((X S h).sub j).I.product μ k ∈ ((X S h).sub j).C.ΓEell →
        ((X S h).sub j).D.admissibleΓ (((X S h).sub j).I.product μ k)) ∧
    (∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, ∀ l,
      (X S h).full.I.productE δ l ∈ (X S h).full.C.ΔEell →
      (X S h).full.D.admissibleΔE ((X S h).full.I.productE δ l))

end Langlands.Stabilization.Geometric
