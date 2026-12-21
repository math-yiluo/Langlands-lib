import Langlands.Stabilization.Geometric.UnramifiedClasses
import Langlands.Stabilization.Geometric.DistributionBasis

/-!
# Products of geometric distributions with bounded classes at unramified places

Let `V ⊆ S` be finite sets of places of a number field `F` containing the archimedean places, and
let `G` be a global `K`-group with central induced torus `Z` and central character `ζ`. Following
J. Arthur, *A stable trace formula I. General expansions* (2002), §2, p. 31, every bounded class
`k ∈ K(G^V_S)` gives an orbital distribution `σ^V_S(k)` on `G^V_S`, and every element `γ` of the
basis `Γ(G^Z_V, ζ_V)` gives the product distribution `γ × k = γ ⊗ σ^V_S(k)` on `G^Z_S`, a finite
linear combination of elements of the basis `Γ(G^Z_S, ζ_S)` (p. 32). The structure
`GlobalCentralTorus.UnramifiedProduct` records these data and their defining properties for
two bases `D_V` and `D_S`. Arthur's set `K^V_ell(G,S)` of classes `k` for which some `γ × k`
involves an element of `Γ_ell(G,S,ζ)` is `UnramifiedProduct.ellipticClasses`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalKGroup

/-- The restriction of a point of `G_S` to the places of a subset `V ⊆ S`. -/
def restrictPoints (G : GlobalKGroup F) {V S : Finset (Place F)} (h : V ⊆ S) :
    G.Points S → G.Points V :=
  fun p => ⟨fun v => p.1 ⟨v.val, h v.property⟩, fun v => p.2 ⟨v.val, h v.property⟩⟩

end GlobalKGroup

namespace GlobalCentralTorus

variable {Z : GlobalCentralTorus G} {ζ : Z.Character}

open Classical in
/-- Products `γ × k` of basis elements `γ ∈ Γ(G^Z_V, ζ_V)` with bounded classes
`k ∈ K(G^V_S)`, expressed in a basis of `Γ(G^Z_S, ζ_S)`.

* `stabilizer`: the character `ζ^V_S` is trivial on the central stabilizer of every element of
  `G^V_S`, so that every class of `G^V_S` modulo `Z^V_S`, in particular every bounded class, is
  orbital for `ζ^V_S`.
* `tests`, `equivariant`: a space of test functions on `G^V_S` with central character
  `(ζ^V_S)⁻¹`.
* `tensor`, `tensor_apply`: the product `f ⊗ g` of tests on `G^Z_V` and on `G^V_S`, restricted to
  `G^Z_S`, with `f` extended by zero outside `G^Z_V`.
* `orbital`, `orbital_support`: the orbital distribution `σ^V_S(k)` of a bounded class, which
  vanishes on tests that vanish on the class.
* `pair`, `pair_apply`: the coordinates of `γ × k` in the basis `D_S`, characterized by
  `(γ × k)(f ⊗ g) = γ(f) σ^V_S(k)(g)`.
* `productClass`, `productClass_mem`, `pair_orbital`: for an orbital class `c` of `G^Z_V` the
  product `c × k` is an orbital class of `G^Z_S` (with its height and central stabilizer
  conditions), and `γ × k` is the corresponding orbital basis element. -/
structure UnramifiedProduct [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} (DV : DistributionBasis ζ V TV)
    {TS : GeometricTests ζ S} (DS : DistributionBasis ζ S TS) where
  subset : V ⊆ S
  stabilizer : ∀ (j : G.Indices (S \ V)) (y h : G.ComponentPoints (S \ V) j)
    (z : Z.Points (S \ V)), Z.embedAt (S \ V) j z * y = h * y * h⁻¹ →
      ζ.onPlaces (S \ V) z = 1
  tests : Submodule ℂ (G.Points (S \ V) → ℂ)
  equivariant : ∀ (g : tests) (j : G.Indices (S \ V)) (y : G.ComponentPoints (S \ V) j)
    (z : Z.Points (S \ V)),
      g.val ⟨j, Z.embedAt (S \ V) j z * y⟩ = ((ζ.onPlaces (S \ V) z : ℂ)⁻¹) * g.val ⟨j, y⟩
  tensor : TV.space →ₗ[ℂ] tests →ₗ[ℂ] TS.space
  tensor_apply : ∀ (f : TV.space) (g : tests) (p : Z.Domain S),
    (tensor f g).val p =
      (if hp : (G.restrictPoints subset (GeometricTests.forgetHeight Z S p)).2 ∈
          Z.domain V (G.restrictPoints subset (GeometricTests.forgetHeight Z S p)).1 then
        f.val ⟨_, ⟨_, hp⟩⟩ else 0) *
        g.val (G.restrictPoints Finset.sdiff_subset (GeometricTests.forgetHeight Z S p))
  orbital : Z.unramifiedClasses V S → tests →ₗ[ℂ] ℂ
  orbital_support : ∀ (k : Z.unramifiedClasses V S) (g : tests),
    (∀ q ∈ k.val, g.val q = 0) → orbital k g = 0
  pair : DV.Γ → Z.unramifiedClasses V S → (DS.Γ →₀ ℂ)
  pair_apply : ∀ (e : DV.Γ) (k : Z.unramifiedClasses V S) (f : TV.space) (g : tests),
    ((pair e k).sum fun d a => a * DS.invariant d (tensor f g)) =
      DV.invariant e f * orbital k g
  productClass : ζ.OrbitalClass V → Z.unramifiedClasses V S → ζ.OrbitalClass S
  productClass_mem : ∀ (c : ζ.OrbitalClass V) (k : Z.unramifiedClasses V S) (p : G.Points S),
    G.restrictPoints subset p ∈ c.val → G.restrictPoints Finset.sdiff_subset p ∈ k.val →
      p ∈ (productClass c k).val
  pair_orbital : ∀ (c : ζ.OrbitalClass V) (k : Z.unramifiedClasses V S),
    pair (DV.orbital c) k = Finsupp.single (DS.orbital (productClass c k)) 1

namespace UnramifiedProduct

variable [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}

/-- Arthur's set `K^V_ell(G,S)` (STF I, §2, p. 31): the bounded classes `k` such that `γ × k`
involves an element of `Γ_ell(G,S,ζ)` for some `γ ∈ Γ(G^Z_V, ζ_V)`. -/
def ellipticClasses (P : UnramifiedProduct DV DS) : Set (Z.unramifiedClasses V S) :=
  {k | ∃ e : DV.Γ, ∃ d ∈ (P.pair e k).support, d ∈ DS.Γell}

end UnramifiedProduct

end GlobalCentralTorus

end Langlands.Stabilization.Geometric
