# Both factors at every component of a mixed pair

`Langlands.Endoscopy.CoTempered.MixedAllFactors` states `MixedAllFactorsStatement`
with universes `u v w i g r o a l b d` in that order. It is a conditional assembly
result for the two families of local comparisons.

## Origin and scope

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §4.4, proof of Lemma 4.4.4, uses compatibility of
Aubert duality with transfer and the twisted identities for the two factors.
The component comparison used in §7.6(c) must allow either factor to contain the
mixed member. The product of signs at a label uses both factors even though the
scalar calculation singles out just two labels. The predicates below separate the
inputs to that comparison in the Library's language of keys. They do not assert
that a packet table supplies these inputs.

## A pair of keys

Fix transfers `D`, a duality `J` and topological data `H` for the GL model.
`MixedAllFactors.Input D J H a b β` allows two ways to compare the source `a`
with the target `b`.

- At degree zero the group indices agree, `β = 1`, and on the source group
  `J.dual` fixes every irreducible and `J.sign` is identically one. The keys then
  coincide by uniqueness of the parameter in dimension zero. The identity of
  normalized distributions follows by evaluating the signed transform directly.
- In the principal transfer case `β² = 1`, ECR1 holds at both keys, every connected
  test at the source admits a matching twisted test, and there is a `KeyChange`
  `X` with sign `β` such that `D.PrincipalAubert a J (D.L a).extendedTheta X.twisted`.
  This permits a mixed source. It includes the principal transfer identity as an
  assumption.

`NegativeInput D J H R y x s z β` permits either this `Input` at the two negative
keys or a `D.Negative R J y x s z` with factor scalar `β`. The latter uses a
co-tempered row only at the specified pair of labels. In particular the negative
key containing a mixed member may use the principal transfer alternative, and an
empty factor of degree zero on either side may use the first alternative without
supplying a GL row.

## The statement

Let `move` be an additive equivalence of labels from `y` to `x`. Assume
`MixedComparisonStatement`, `MixedFactorComparisonStatement` and
`TransportMatchingStatement`. Fix functions `β` and `γ` on the labels of `y`.
For every `s` assume `Input` on the positive keys at `s` and `move s` with `β s`,
and `NegativeInput` for these labels with `γ s`. Assume also
`MixedAllFactors.Conditions D J y x move`, comprising the following properties.

- The duality map is surjective on each group. The signs square to one on the
  source group and on its positive and negative factor groups. The ambient groups
  agree and `move` preserves the determinant. In the even orthogonal case one has
  component tests and determinant twists acting on the two packets, intertwined by
  the transported duality, with the source signs invariant under twisting.
- A supported target test decomposes in character values into a finite sum of
  supported tests with matching pure tensors. A supported matching pair at the
  target transports to the source with matching factor tests equal up to the
  change of types.
- Endoscopic Aubert compatibility holds at every source label, and ECR2 holds
  at `y`. The virtual characters at `y` on supported tests are the signed
  characters of their duals. `VirtualAt` requires the same formula at component
  zero on connected tests at each of the two source factor keys.

Then there exists a `MixedPairing.Comparison D y x` with the prescribed `move`,
with duality agreeing pointwise with `J.dual` up to heterogeneous equality,
sign function `J.sign` on the source group, and positive and negative scalars
`β s` and `γ s` at every label `s`.
