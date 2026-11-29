# Inertia invariants of the rational Tate module over a strictly Henselian trait

`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateStatement` compares the part of
the rational `ℓ`-adic Tate module of an abelian variety fixed by inertia with the rational
`ℓ`-adic Tate module of the identity component of the special fibre of its Néron model. The
module states the proposition and does not prove it.

## Statement

The universe is `u`. The data are:

- a discrete valuation ring `W` that is a `HenselianLocalRing` with separably closed residue
  field (`IsSepClosed (ResidueField W)`), that is, a strictly Henselian discrete valuation
  ring, and a fraction field `L` of `W` (`IsFractionRing W L`);
- an abelian scheme `A` over `Spec L` and a Néron model `N : NeronModel W L A`;
- a prime `ℓ` with `IsUnit (ℓ : W)`;
- an algebraically closed field `Ω` in universe `u`, a geometric point
  `s : Spec Ω ⟶ Spec L`, and a family `hu` of invertibility witnesses for the powers of `ℓ`
  in `Γ(Spec L, ⊤)`;
- a commutative group scheme `J` over `Spec k`, where `k` is
  `AlgebraicClosure (ResidueField W)`, with a homomorphism `i : J ⟶ N.geometricSpecialFibre`
  such that `CommGroupScheme.groupHom i` satisfies `GroupScheme.IsRelativeIdentityComponent`
  for `N.geometricSpecialFibre`: `i` is an open immersion onto the identity component of the
  geometric special fibre of `N`.

Write `ρ` for
`Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
torsionFiniteEtale A ℓ hu`, the action of the finite étale fundamental group
`FundamentalGroup s (geometricFiberFinite s)` of `Spec L` on the rational Tate module
`Tate.PrimeAdic.Rational A (Over.mk s) ℓ` of `A` at `s`, defined in
`Langlands/AbelianScheme/Tate/PrimeMonodromy.lean`. Its arguments `geometricFiberFinite s`
(finiteness of the geometric fibres of finite étale covers) and `torsionFiniteEtale` (the
`n`-torsion of an abelian scheme is finite étale when `n` is invertible) are theorems of the
Library, so `ρ` is the monodromy action of the fundamental group on the `ℓ`-power torsion
points of `A` over `s`. The fixed part is the submodule

`⨅ g, LinearMap.ker ((ρ g).toLinearMap - 1)`

of vectors fixed by every `ρ g`. The conclusion is that a `ℚ_ℓ`-linear isomorphism exists
from this fixed part to `GroupScheme.Tate.PrimeAdic.Rational J.toGrp (Over.mk (𝟙 _)) ℓ`, the
rational `ℓ`-adic Tate module of `J` formed from its points over `Spec k` itself. Since `k`
is algebraically closed, these are the geometric points of `J`. The isomorphism is not
required to be canonical or compatible with any further structure.

## Relation to the source

Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX (Lecture Notes in
Mathematics 288, 1972), in the registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, section 2:

- For a Henselian trait `S`, (2.2.3.1) splits every quasi-finite separated `S`-scheme into a
  part finite over `S` and a part concentrated on the generic fibre. Applied to the torsion
  group schemes `_{ℓ^ν}A^o` of the identity component `A^o` of the Néron model, which are
  quasi-finite and flat when `ℓ` differs from the residue characteristic (Lemme 2.2.1), the
  finite parts form the "partie fixe" `T_ℓ(A^o)^f` (2.2.3.2), and (2.2.3.3) identifies its
  special fibre with the Tate module `T_ℓ(A_o^o)` of the identity component of the special
  fibre.
- Proposition 2.2.5 identifies the geometric generic points of `T_ℓ(A^o)^f` with the
  invariants `T_ℓ(A(K̄))^I` of the inertia group. The proof uses the Néron mapping property
  to identify the `ℓ^ν`-torsion points fixed by inertia with points of the finite part of
  `_{ℓ^ν}A`, and the fact that points infinitely divisible by `ℓ` specialize into the identity
  component.

Over a strictly Henselian `W` a finite étale `W`-scheme is a disjoint union of copies of
`Spec W`, so the geometric points of the generic fibre of `T_ℓ(A^o)^f` and the points of its
special fibre over the residue field are both its `W`-points (2.2.4).
Together, (2.2.3.3) and 2.2.5 then give `T_ℓ(A(K̄))^I ≅ T_ℓ(A_o^o)(k_0)`, with `k_0` the
residue field. The Lean statement is the consequence of this isomorphism after the following
translations.

- When `W` is strictly Henselian, the finite étale fundamental group of `Spec L` at a
  geometric point is the absolute Galois group of `L`, which is the inertia group `I` of the
  source. The fixed part of `ρ` is therefore `V_ℓ(A)^I`.
- The source works with integral Tate modules; the Lean statement tensors with `ℚ_ℓ`, which
  preserves the isomorphism and identifies `(T_ℓ ⊗ ℚ_ℓ)^I` with `T_ℓ^I ⊗ ℚ_ℓ`, since every
  vector of `T_ℓ ⊗ ℚ_ℓ` is a power of `ℓ⁻¹` times the image of a vector of `T_ℓ`.
- The Lean statement uses the identity component of the special fibre after base change to
  the algebraic closure `k` of the separably closed residue field `k_0`. Identity components
  commute with field extension. Since `ℓ` is invertible in `k_0`, the `ℓ`-power torsion of the
  identity component of the special fibre is finite étale over `k_0`, so its points over the
  separably closed field `k_0` are its points over `k`. Hence the Tate module at `k_0`-points
  of `A_o^o` agrees with the Tate module at `k`-points of the geometric identity component `J`.
- `J` is any identity component in the sense of `GroupScheme.IsRelativeIdentityComponent`;
  two such are open immersions with the same image, hence isomorphic compatibly with their
  maps to `N.geometricSpecialFibre`, so the conclusion does not depend on the choice.
