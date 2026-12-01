import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionEulerPoincareFormulaSteps

/-!
# Two inputs for the Euler characteristic formula of sheaves trivialized by a cyclic cover

Let `X` be a proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open and
`c` a finite étale Galois cover of `U` with finite group `Q`. For a representation `N` of `Q`
over a ring `Λ`, write `F_N` for the sheaf of `Λ`-modules on `U` attached to `N` by `c`
(`Scheme.GaloisCover.associatedModuleFunctorOver`, the sheaf of `Q`-equivariant locally constant
sections with values in `N`). This module states, as propositions, two properties of the sheaves
`F_N`; it does not prove them:

* `CyclicGaloisCoverCompactEulerTwistStatement`: if `Q` is cyclic of order prime to the
  characteristic `ℓ` of the finite coefficient field `Λ` and `c` has connected total space, then
  `χ_c(U_k̄, F_N)` does not change when `N` is twisted by an automorphism of `Q`. Raynaud does
  not state this. It is derived from Weil's formula for the characters of a group of
  automorphisms of a connected proper smooth curve on its `ℓ`-adic cohomology (Serre, *Local
  Fields*, Ch. VI, §4, Proposition 7, p. 106), the character identity that Raynaud reduces
  modulo `ℓ` in his proof of Lemme 2 (Raynaud 1965, §4, formula (4), p. 136), adapted to the
  compactly supported cohomology of the open cover.
* `GaloisCoverBoundaryModuleStatement`: for every ideal `𝔮` of the integral closure of
  `Γ(C, W)` in `K(C)^sep`, with `K_𝔮` the fixed field of the stabilizer of `𝔮`, the local Galois
  module `torsionBoundaryModule` of `F_N` (the geometric stalk of `F_N` with its action of
  `Gal(K(C)^sep / K_𝔮)`) is `N`, with `Gal(K(C)^sep / K_𝔮)` acting through a homomorphism
  `ψ : Gal(K(C)^sep / K_𝔮) →* Q` that depends only on `c` and `𝔮`. This is the description of
  the stalks by evaluation at a point of a torsor fibre. It underlies Raynaud's computation in
  the proof of Lemme 2, where the sheaf attached to the cover is given by the function module
  `Hom(G, M')` and its local terms are computed on the stabilizer `G_{x'}` of a point `x'`
  (Raynaud 1965, §4, pp. 134–135).

Together with additivity, the finite direct image step (Raynaud 1965, §4, Lemme 1) and the
induction step (§4, p. 137) of `TorsionEulerPoincareFormulaSteps`, they reduce the Euler
characteristic formula for sheaves trivialized by a cyclic cover of order prime to `ℓ` to a
statement about additive functions on representations of a cyclic group
(`Langlands.FiniteRep.CyclicTwistInvariantVanishingStatement`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

set_option synthInstance.maxHeartbeats 400000 in
/-- **Twisting by an automorphism of a cyclic group does not change `χ_c`.** Let `X` be a
proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite
field of characteristic `ℓ` different from that of `k`, `c` a finite étale Galois cover of `U`
with cyclic group `Q` of order prime to `ℓ` and connected total space, `α` an automorphism of
`Q` and `M` a finite-dimensional representation of `Q` over `Λ`. Then the sheaves attached by
`c` to `M` and to its twist `Rep.res α M` (`g` acting as `α g`) have the same compactly
supported Euler characteristic `χ_c(U_k̄, -)`.

Origin of the statement: let `P` be the total space of `c`. Since `|Q|` is prime to `ℓ`,
`χ_c(U_k̄, F_M)` is the dimension of the `Q`-invariants of the virtual representation
`H_c^*(P_k̄, Λ) ⊗ M`, hence is computed by the pairing of Brauer characters
`|Q|⁻¹ Σ_g L(g) · β_M(g⁻¹)`, where `L(g)` is the alternating trace of `g` on
`H_c^*(P_k̄, ℚ_ℓ)`. The `L(g)` are rational integers. The scheme `P_k̄` may be disconnected even
though `P` is connected (for example when the cover contains a constant field extension); `Q`
permutes its connected components `P_1, …, P_r`. As `H_c^*(P_k̄, ℚ_ℓ)` is the direct sum of the
`H_c^*(P_i, ℚ_ℓ)` and `g` maps the summand of `P_i` to that of `g(P_i)`, only the components
stabilized by `g` contribute to `L(g)`. On a component `P_i` stabilized by `g`, the stabilizer
`Q_i` of `P_i` acts freely on the smooth connected curve `P_i` and extends to its smooth
compactification `P̄_i`, a connected projective nonsingular curve over `k̄` (when `P_i` is
proper, for instance when `U = X`, `P̄_i = P_i` and the boundary is empty). Weil's formula for
the characters of `Q_i` on the `ℓ`-adic cohomology of `P̄_i` (Serre, *Local Fields*, Ch. VI,
§4, Proposition 7, p. 106: `h = E(P̄_i / Q_i) · r_{Q_i} − Σ_P a_P`, the Lefschetz fixed point
formula for `g ≠ 1` and the Hurwitz formula for `g = 1`) shows that the alternating trace of
`g` on `H^*(P̄_i, ℚ_ℓ)` is a rational integer; the alternating trace of `g` on
`H_c^*(P_i, ℚ_ℓ)` is that integer minus the number of points of the finite set `P̄_i ∖ P_i`
fixed by `g`. Raynaud reduces Weil's character identity modulo `ℓ` in his proof of Lemme 2
(Raynaud 1965, §4, formula (4), p. 136); the twist invariance stated here is derived from it,
for compact supports. An automorphism of the cyclic group `Q` is a power map `g ↦ g^t` with `t`
prime to `|Q|`, and the
character of a representation in characteristic zero satisfies `L(g^t) = σ_t(L(g))` for the
Galois automorphism `σ_t : ζ ↦ ζ^t` of the cyclotomic field; for rational values,
`L(g^t) = L(g)`, and the pairing is unchanged when `M` is replaced by its twist. -/
def CyclicGaloisCoverCompactEulerTwistStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (Q : Type u) [Group Q] [Finite Q] [IsCyclic Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U)
      [ConnectedSpace c.P], ¬ ringChar Λ ∣ Nat.card Q →
    ∀ (α : Q ≃* Q) (M : Rep.{u + 1} Λ Q), FiniteDimensional Λ M.V →
      torsionCompactEulerCharacteristic Λ (openOver X U).hom
          ((c.associatedModuleFunctorOver Λ).obj (Rep.res α.toMonoidHom M)) =
        torsionCompactEulerCharacteristic Λ (openOver X U).hom
          ((c.associatedModuleFunctorOver Λ).obj M)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The local Galois module of the sheaf attached to a representation.** Let `C` be an
integral scheme, `U` and `W` nonempty opens of `C`, `𝔮` an ideal of the integral closure of
`Γ(C, W)` in `K(C)^sep`, and `c` a finite étale Galois cover of `U` with finite group `Q`. Let
`K_𝔮 = placeDecompositionField C W 𝔮` be the fixed field of the stabilizer of `𝔮` in
`Gal(K(C)^sep / K(C))`. (When `C` is a smooth integral curve over a field, `W` an affine open and
`𝔮` a maximal ideal above a closed point of `W`, `𝔮` defines a place of `K(C)^sep` and `K_𝔮` is
its decomposition field.) There is a homomorphism `ψ : Gal(K(C)^sep / K_𝔮) →* Q` such that,
for every field `Λ` and every representation
`N` of `Q` over `Λ`, the local Galois module `torsionBoundaryModule Λ F_N 𝔮` of the sheaf `F_N`
attached to `N` by `c` is isomorphic, as an abelian group with an action of
`Gal(K(C)^sep / K_𝔮)`, to `N` with `σ` acting as `N.ρ (ψ σ)`.

Origin of the statement: `torsionBoundaryModule Λ F_N 𝔮` is the stalk of `F_N` at the geometric
point `t : Spec K(C)^sep → Spec K_𝔮 → U`. The fibre of the cover over `t` is a `Q`-torsor; a
point `x` of it identifies the stalk of `F_N`, the equivariant maps from the fibre to `N`, with
`N` by evaluation at `x`. An element `σ` of the Galois group moves `x` to `g_σ · x` for a unique
`g_σ ∈ Q`. Since the actions of `Q` and of the Galois group on the fibre commute,
`g_{στ} = g_τ g_σ`, so `σ ↦ g_σ⁻¹` is a homomorphism; when `σ` acts on equivariant maps by
precomposition with `σ⁻¹`, evaluation at `x` intertwines `σ` with `N.ρ (g_σ⁻¹)`, independently of
`N` and `Λ`. This description of the stalks by evaluation at a point of a torsor fibre
underlies Raynaud's computation in the proof of Lemme 2 (Raynaud 1965, §4, pp. 134–135), where
the sheaf attached to the cover is given by the function module `Hom(G, M')` and its local terms
are computed on the stabilizer `G_{x'}` of a point `x'` above a closed point. -/
def GaloisCoverBoundaryModuleStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (W : C.Opens) [Nonempty W]
    (𝔮 : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (Q : Type u) [Group Q] [Finite Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U),
    ∃ ψ : Gal(SeparableClosure C.functionField/placeDecompositionField C W 𝔮) →* Q,
      ∀ (Λ : Type (u + 1)) [Field Λ] (N : Rep.{u + 1} Λ Q),
        ∃ e : (torsionBoundaryModule Λ ((c.associatedModuleFunctorOver Λ).obj N) 𝔮).V ≃+ N.V,
          ∀ σ m, e (((torsionBoundaryModule Λ ((c.associatedModuleFunctorOver Λ).obj N)
            𝔮).ρ σ).asHom.hom m) = N.ρ (ψ σ) (e m)

end Langlands.Henniart.Laumon
