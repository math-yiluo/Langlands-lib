# Completion squares on continuous exact Weil classes

`Langlands.Global.completionWeilExactSquare` proves
`Langlands.Global.CompletionWeilExactSquareStatement` from
`Langlands.Global.CompletionWeilExactSquareStatement`. It holds at the four
independent universes of the statement: `u` for the number fields, `uF` for
\(K\), `uE` for \(M\) and `uW` for the representation carriers. There are no
further hypotheses. The theorem is
`continuousRestrict_completionWeilTransport_square` applied to the binders of
the statement.

## Results of the module

- `Langlands.VirtualRepresentation.ExactGrothendieckGroup.continuousRestrict_comp`:
  take continuous homomorphisms `a : H →ₜ* G` and `b : J →ₜ* H` of topological
  groups in three independent universes. Then
  `(continuousRestrict b).comp (continuousRestrict a) = continuousRestrict (a.comp b)`.
  It is the published `restrict_comp` of `Langlands.VirtualRepresentation.ExactRestriction`
  for the continuity predicates.
- `Langlands.Weil.Local.continuousRestrict_extensionWeilMap_comp`: take p-adic
  fields `F`, `E`, `L` in independent universes `uF`, `uE`, `uL`, and
  \(\mathbb{Q}_p\)-algebra maps `f : F → E` and `g : E → L`. For every
  continuous exact class `x` of `localWeilGroup F`, restricting `x` along
  `extensionWeilMap F E f` and then along `extensionWeilMap E L g` gives the
  same result as restricting along `extensionWeilMap F L (g.comp f)`.
- `Langlands.Global.continuousRestrict_completionWeilTransport_square`: the
  equality of the statement for given data.
- `Langlands.Global.completionWeilExactSquare`: the statement.

## Proof of the composition law

`extensionWeilMap F E f` is built from `extensionClosureEquiv F E f`, Mathlib's
chosen isomorphism \(\bar F \cong \bar E\) of algebraic closures over `f`.
Let \(d\) be the composite of `extensionClosureEquiv F E f` and
`extensionClosureEquiv E L g`, and let \(e\) be `extensionClosureEquiv F L (g.comp f)`.
Both lie over \(g \circ f\) on \(F\), so \(\kappa = d^{-1} \circ e\) is an
\(F\)-automorphism of \(\bar F\). It is built with `AlgEquiv.ofRingEquiv` as
an element of `Field.absoluteGaloisGroup F.Carrier`.

By `extensionClosureLift_galoisMap`, for every \(\sigma\) in the absolute
Galois group of \(L\),
\[
  \iota_f(\iota_g(\sigma)) = \kappa\,\iota_{g\circ f}(\sigma)\,\kappa^{-1},
\]
where \(\iota\) is `extensionGaloisMap`. The maps `localProjection_extensionWeilMap`
and `localProjection_galoisConjugationWeil` compute projections, and
`localProjection_injective` holds. Together they give the equality
`(extensionWeilMap F E f).comp (extensionWeilMap E L g) = (galoisConjugationWeil F κ).comp (extensionWeilMap F L (g.comp f))`
of continuous homomorphisms.

This repeats the construction of `FiniteGaloisTower.towerCorrection` and
`FiniteGaloisTower.extensionWeilMap_comp`, which have all three fields in one
universe. Here the fields may lie in different universes. `continuousRestrict_comp`
rewrites both sides as single restrictions. Then
`ExactGrothendieckGroup.continuousRestrict_galoisConjugationWeil`
(module `Langlands.VirtualRepresentation.Weil.GaloisConjugationExact`)
removes the conjugation.

## Proof of the square

Substitute \(p\) by `residuePrime v`. Then `completionWeilTransport v hp K α`
is by definition `extensionWeilMap (padicField v) K α.symm`, because the
prime transport `padicFieldAtWeilEquiv v rfl` is the identity.

On the upper side, let \(D\) be `towerPadicField v w`, which is
`padicFieldAt w (residuePrime_eq v w)`. By proof irrelevance,
`completionWeilTransport w hq M β` is `extensionWeilMap D M β.symm` followed
by `padicFieldAtWeilEquiv w (residuePrime_eq v w)`. `completionWeilMap v w`
is `extensionWeilMap (padicField v) D (completionPadicAlgHom v w)`.

The hypothesis of the square gives
`f.comp α.symm = β.symm.comp (completionPadicAlgHom v w)` as
\(\mathbb{Q}_p\)-algebra maps \(F_v \to M\). The composition law is applied
twice:

- to \(F_v \to K \to M\), at universes `u`, `uF`, `uE`, for the left side;
- to \(F_v \to E_w \to M\), at universes `u`, `u`, `uE`, for the restriction
  along `completionWeilMap v w` followed by `extensionWeilMap D M β.symm`.

So both are restriction along one composite. On the right side,
`continuousRestrict_comp` combines the two restrictions. The prime transport
cancels its inverse (`ContinuousMulEquiv.symm_apply_apply`), leaving the same
composite.

## Source

The statement page cites John Tate, *Number theoretic background*, Proc.
Sympos. Pure Math. 33, Part II (1979), pp. 3–26, registered as
`tate-1979-number-theoretic-background`. The retained `Part II.pdf` has
SHA-256 `c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`.

In (2.1), printed p. 9 (PDF p. 18), Tate observes that essentially inner
automorphisms act as the identity on \(M(W_F)\) and \(R(W_F)\). He deduces
that for a place \(v\) of a global field \(F\), the restriction map
\(R(W_F) \to R(W_{F_v})\) depends only on \(v\). It does not depend on the
embedding \(i_v\) of algebraic closures or on the map \(\theta_v\) of (1.6.1).
The independence from \(i_v\) comes from (1.5.1), printed p. 7 (PDF p. 16),
which describes the automorphisms of a Weil group that are compatible with
absolute Galois elements. For a nonarchimedean local field (a "Z-case") these
are the conjugations by absolute Galois elements, and (1.5.1) shows that
they are essentially inner.

The proof here uses the local form of this independence. The two paths
around the square are closure embeddings that differ by an absolute Galois
automorphism of \(F_v\). The resulting conjugation of the Weil group acts
trivially on continuous exact classes by
[GaloisConjugationExact.md](../VirtualRepresentation/Weil/GaloisConjugationExact.md).
