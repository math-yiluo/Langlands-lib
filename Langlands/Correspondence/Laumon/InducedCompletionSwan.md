# Swan conductors of an induced representation at a closed point of a curve

Module `Langlands.Correspondence.Laumon.InducedCompletionSwan`.

## Statement

`Langlands.Henniart.Laumon.InducedCompletionSwanStatement` (universes `u` of the curves and `v`
of the representation carrier). This module states it and does not prove it.

Hypotheses on `k`, `ℓ`, `X`, `Y`, `f`, `hgen` and separability are those of
`FinitePushforwardSwanStatement` (module
`Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`). The statement quantifies
over:

* `τ : SeparableClosure K(Y) ≃+* SeparableClosure K(X)` with `hτ`: `τ` is the identity on `K(X)`;
* `A : FiniteRepresentation (PadicAlgCl ℓ) Gal(K(Y)^sep/K(Y))`, continuous
  (`IsLadicContinuous`) and with a finite model (`IsLadicDefinedOverFiniteExtension`);
* a closed point `x : X.left.finitePoints`, a completion choice `cx : PointCompletionChoice X.left x`,
  and a completion choice `cy y : PointCompletionChoice Y.left y` at every closed point `y` of `Y`.

It asserts, in `ℝ`,

`deg x · sw_x(Ind A) = Σᶠ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) · dim A)`,

where

* `Ind A = FiniteRepresentation.induceAlong (galoisTransportHom τ hτ) _ A`, a representation of
  `Gal(K(X)^sep/K(X))` (module `Langlands.Correspondence.Laumon.GaloisTransportEmbedding`);
* `sw_x(Ind A) = ladicSwan cx.datum.φ.symm (restrict ι_x (Ind A))`. Here `ι_x` is
  `AlgEquiv.restrictScalarsHom K(X)` from the decomposition group
  `Gal(K(X)^sep/placeDecompositionField X cx.W cx.Q)` of the place `cx.Q` above `x`, and `φ` is
  the isomorphism of the completion datum with the absolute Galois group of `κ((t))`. This is
  the expression of `completionSwan` with `restrict ι_x` of a generic representation in place of
  `boundaryMonodromy`;
* `sw_y(A) = ladicSwan (cy y).datum.φ.symm (restrict ι_y A)`, likewise at `y`;
* `deg` is `degreeOver`, `δ_y` is `curveDifferentExponent f.left y` and `e_y` is
  `f.left.ramificationIndex y`; the coefficient `δ_y + 1 − e_y` is formed in `ℤ`.

## Mathematical content

Let `D` be the decomposition group of the place `cx.Q` above `x`. Let `H = Gal(K(X)^sep/τ K(Y))`
be the image of `Gal(K(Y)^sep/K(Y))`. By Mackey's formula, the restriction of `Ind A` to `D` is
the direct sum, over the double cosets `D \ Gal(K(X)^sep/K(X)) / H`, of the representations of
`D` induced from `D ∩ gHg⁻¹` of the conjugates of `A`. These double cosets correspond to the
places of `K(Y)` above `x`, that is to the points `y` of `Y` above `x`, since `Y` is normal and
`f` is finite. The group `D ∩ gHg⁻¹` corresponds to a decomposition group of a place above `y`
in `Gal(K(Y)^sep/K(Y))`.

The completion datum `cx` identifies `D` with the absolute Galois group of `F = κ(x)((t))`. Under
it, the subgroup belonging to `y` becomes the absolute Galois group of a finite separable
extension `E_y / F`, the completion of `K(Y)` at `y`. For it, `e(E_y/F) = e_y`,
`f(E_y/F) · deg x = deg y`, and `δ(E_y/F) = δ_y`. The different is preserved by completion
(Serre, *Local Fields*, `serre-1979-local-fields`, III §4, Proposition 10, printed p. 52). The
Swan conductor is additive in direct sums. For a finite separable extension `E / F` with
residue degree `f`, ramification index `e` and different exponent `δ`, the corollary to Serre's
Proposition 4 (*Local Fields*, VI §2, printed pp. 101–102) gives the Artin conductor of an
induced representation, `a(Ind V) = v_F(𝔡_{E/F}) dim V + f a(V)`, where `v_F(𝔡_{E/F}) = f δ` for
the discriminant `𝔡_{E/F}`. Since `dim Ind V = e f dim V` and the inertia invariants of `Ind V`
have dimension `f dim V^{I_E}`, subtracting the tame parts gives the Swan version
`sw(Ind V) = f (sw(V) + (δ + 1 − e) dim V)`. Serre states the formula for representations of
finite Galois groups. For `ℓ` prime to the residue characteristic, the Swan conductor of an
`ℓ`-adic representation is determined by the action of wild inertia, which factors through a
finite quotient (Laumon 1987, `laumon-1987-fourier-weil`, (2.1.2.2), p. 152). Applied to `E_y / F`, the formula gives the summand
of `y`, `f(E_y/F) (sw_y(A) + (δ_y + 1 − e_y) dim A)`. Multiplying by `deg x` gives the formula. This is
the comparison of the local terms at `x` and at the points above it in Raynaud's proof
(Séminaire Bourbaki 286, `raynaud-1965-bourbaki-286-euler-poincare`, §4, proof of Lemme 1,
printed p. 134).

The Swan conductors computed through completion data do not depend on the choices of `cx` and
`cy`. For the local monodromy of a lisse sheaf, `LocalTermsStatement` in module
`Langlands.Correspondence.Laumon.EulerPoincare` states this independence.
