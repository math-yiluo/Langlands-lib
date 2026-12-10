# The compatible action scheme of the Harris order over `S`-integers

Kottwitz's relative construction (§5) imposes the involution condition and
the determinant condition on a scheme of endomorphisms over the ordinary
moduli of polarized abelian schemes. This module carries out that
construction away from a finite set of places, for the integral Harris
order itself rather than for a prime-local order.

Fix a finite set \(T_0\) of finite places of \(K\), write
\(\mathcal O_{K,T_0}\) for the ring of \(T_0\)-integers of \(K\), and fix a
polynomial \(f\) with coefficients in \(\mathcal O_{K,T_0}\) in the
variables indexed by the integral basis of the order
`D.harrisHodgePELIntegralOrder C`. The base is a scheme \(S\) with a
morphism \(s\colon S\to\operatorname{Spec}\mathcal O_{K,T_0}\). Pushing the
coefficients of \(f\) to the global sections of \(S\) along \(s\) gives the
polynomial used in the determinant condition.

`GlobalCompatibleAction` takes an abelian scheme \(B\) over \(S\), a
supplied `DualWitness B` together with `Prerequisites.{0}`, which build the
dual \(B^\vee\), an actual map \(\lambda\colon B\to B^\vee\), and a ring
homomorphism \(a\) from the order to the endomorphisms of \(B\). It is the
conjunction of two conditions:

- the Rosati equation \(\lambda\circ a(x^*)=a(x)^\vee\circ\lambda\) for
  every \(x\) in the order, where \(x\mapsto x^*\) is
  `D.harrisHodgePELIntegralInvolution C` and \(a(x)^\vee\) is the
  endomorphism of \(B^\vee\) given by the contravariant `DualWitness.map`;
  both composites go from \(B\) to \(B^\vee\);
- `LieDeterminantCondition` for the action on the Lie algebra, the integral
  basis of the order and the pushed-forward polynomial \(f\).

`globalCompatibleAction_iso` proves that an isomorphism of abelian schemes
that intertwines the two actions and carries one map to the dual to the
other preserves the conjunction. The Rosati equations transform by
contravariance of the dual. On a free chart of the Lie algebra the
isomorphism conjugates the matrices of the basis elements, which leaves
the determinant polynomial unchanged.

`globalActionConditionLocus` is the fibre product over \(S\) of the closed
Rosati locus and the closed determinant locus of an actual action. Its
structure map is a closed immersion. `globalActionConditionLocus_nonempty_iff`
proves that a scheme \(T\) over \(S\) admits a map to it over \(S\) exactly
when the pulled-back action satisfies `GlobalCompatibleAction` over \(T\),
with the pulled-back map to the dual and the composite \(T\to S\to
\operatorname{Spec}\mathcal O_{K,T_0}\). Transporting the coefficients of
\(f\) along \(s\) and then pulling the resulting polynomial back along
\(T\to S\) gives the coefficient transport of \(f\) along the composite
\(T\to S\to\operatorname{Spec}\mathcal O_{K,T_0}\).

Now let \(S\) be locally Noetherian and let \(R\) be a separated, locally
finite type scheme over \(S\) that represents the relative endomorphisms
of \(B\) on locally Noetherian tests. The integral basis of the order gives
the scheme of actual actions and its universal action.
`globalRelativeActionLocus` is the condition locus of the universal action,
viewed over \(S\). Its inclusion `globalRelativeActionLocusInclusion` into
the scheme of actual actions is a closed immersion and a monomorphism.
The composite to \(S\) is separated and locally of finite type, so the
locus is locally Noetherian.

`globalRelativeActionLocus_factors_iff` concerns a locally Noetherian test
\(T\) over \(S\) and a map \(g\) from \(T\) to the scheme of actual
actions. It proves that \(g\) factors through the inclusion exactly when
the action that \(g\) classifies on the direct pullback of \(B\) to \(T\)
satisfies `GlobalCompatibleAction`, with the direct pullback of
\(\lambda\). The proof compares the direct pullback with the successive
pullback through the scheme of actual actions by the canonical base-change
isomorphism, and applies `globalCompatibleAction_iso`.

`globalRelativeActionLocusHomEquiv` therefore identifies the maps from a
locally Noetherian test into the locus with the actions of the order on
the direct pullback that satisfy `GlobalCompatibleAction`.
`globalRelativeActionLocusHomEquiv_apply` proves that the classified action
is the restriction of the universal action.
`globalRelativeActionLocusHomEquiv_comp` proves that the equivalence
commutes with restriction of actions along maps of tests.

Reference. R. E. Kottwitz, *Points on Some Shimura Varieties over Finite
Fields*, J. Amer. Math. Soc. **5** (1992), §5, pp. 389–392.
