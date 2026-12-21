# Simultaneous quotient counts and change of lattice

`Langlands.Ngo.Counting.CompactCountingStatement` is a conditional
form of the counting and refinement formulas of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§8.1.1–6 and 8.1.9–13,
pp. 136–140, including the extension formula after Proposition 8.1.13.
It assumes [`CompactRealizationStatement`](CompactRealization.md).

For a finite field \(k=\mathbf F_q\) and a prime \(\ell\) invertible
in \(k\), choose one extension \(E\) and its finite étale pullbacks
\(T\) from the premise. The conclusion keeps the separated comparisons
and equivariant localization properties of both. All four conclusions
below use the same \(E\) and \(T\), chosen before any group, scheme,
stack, lattice, character or degree. The characteristic hypotheses on
\(k\) and \(\bar k\) are those of the premise.

The coefficients are \(C=\overline{\mathbf Q}_\ell\). On separated
finite type schemes \(E.H(X,i)\) compares with \(H_c^i(X_{\bar k},C)\)
with its geometric Frobenius and pullbacks by geometric automorphisms.
For general finite type schemes the formulas use the groups and
operators of the assumed extension. Write \(\sigma\) for geometric
Frobenius and \(F_i\) for the restriction of \(E.F(X,i)\) to the
simultaneous character space for translation pullbacks. Put
\[
  S_n(X,\chi)=\sum_i(-1)^i\operatorname{Tr}(F_i^n).
\]
The same operators work for every positive \(n\). The finite
dimensionality and boundedness in `CompactExtension` apply in all
degrees. The statement makes no identification of an arbitrary
extension with an independently constructed cohomology theory on
nonseparated schemes.

## Finite type actions

[`SchemeCounts`](FiniteTypeTrace.md) treats a commutative group
scheme \(G\) acting on \(X\), both of finite type. Write
\(P=G(\bar k)\), \(c:P\to\pi_0(G_{\bar k})\) and
\(N_n=|(\ker c)^{\sigma^n}|\). For a Frobenius-invariant component
character, write \(\chi\) for its pullback to \(P\). The groupoid
of pairs \((x,p)\) with \(p\sigma^n(x)=x\) is essentially finite.
An arrow labelled \(h\) sends the pair to
\((hx,hp\sigma^n(h)^{-1})\). The first conclusion is
\[
  N_n\sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|}
      = S_n(X,\chi).
\]
Here `FixedKernel` gives the neutral factor \(N_n\). In the
rational description it is the order of \(G^0\) over the extension
of degree \(n\). The convention for the label \(p\) uses geometric
Frobenius throughout.

The second conclusion gives finiteness of the groupoid of rational
quotient objects, smoothness of the point module and a torsor class
weight \(\mathrm{cl}\) in \(H^1(k,P)\). For each character \(\kappa\)
of this group there is a component lift with pullback \(\chi\)
evaluating on a cocycle at geometric Frobenius as \(\kappa\) evaluates
on its class. The rational sum is written over the skeleton in Lean.
\[
  |G^0(k)|\sum_{[B]}\frac{\kappa(\mathrm{cl}(B))}
                             {|\operatorname{Aut}(B)|}
      = S_1(X,\chi).
\]
Every endomorphism of a quotient object is invertible. The denominator
is therefore `Nat.card (B ⟶ B)`, as in
[`weightedCard`](../../CategoryTheory/GroupoidCardinality.md).

## Lattice quotients

[`LatticeCounts`](FiniteTypeLattice.md) allows \(G,X\) locally of
finite type. It requires finitely generated geometric components,
quasi-compact geometric stabilizers and represented finite type
quotients \(Q=G/L\), \(Y=X/L\) by a discrete torsion-free subgroup.
The action descends and the twist groupoids of the original action
are essentially finite in every positive degree. For a field
isomorphism \(e:C\to K\), a Frobenius-invariant \(K\)-valued
character of \(P\) trivial on \(L(\bar k)\) descends to an invariant
component character of \(Q\) after transport by \(e^{-1}\).
The normalized sum on the original action is \(e(S_n(Y,\chi_Q))\)
for the resulting character \(\chi_Q\) on \(Q(\bar k)\).

In degree one the twist classes also give a weight in the torsion of
the Frobenius coinvariants. The corresponding formula applies to each
character of that torsion group and each extension to the coinvariants
trivial on the lattice. It keeps the original factor \(N_1\) and
weights the original twist groupoid.

## Stack twists and refinement

[`CoarseCounts`](FiniteTypeDM.md) assumes a Deligne–Mumford stack with
quasi-compact diagonal, a coarse scheme and a `GeometricStackAction`
compatible with the action on that scheme and the powers of Frobenius.
The input group and coarse scheme are locally of finite type. There
are two cases, the finite type action and the represented lattice
quotients under the hypotheses above. In each case the sum is over
the **stack** twist groupoid with its full automorphism groups,
including automorphisms inside the fibre. The trace uses the coarse
scheme or its lattice quotient. This gives no comparison with intrinsic
stack cohomology.

[`RefinementComparison`](FiniteTypeTransfer.md) assumes a finite-index
inclusion \(L'\subseteq L\), represented quotient groups locally of
finite type, represented finite type orbit quotients with compatible
actions, and quasi-compact geometric stabilizers. The unique comparison
\(r:X/L'\to X/L\) is finite étale surjective. For characters agreeing
on pullback to \(P\), there is a unique family of isomorphisms from
the finer character spaces to the coarser ones whose composites with
\(T.map(r,i)\) are the inclusions of the finer spaces. They commute
with every pair of restricted Frobenius operators. This last assertion
does not require Frobenius invariance to define the comparison.

The four predicates in `CompactCounting` are the conclusions of
`FiniteTypeTraceStatement`, `FiniteTypeLatticeStatement`,
`FiniteTypeDMStatement` and `FiniteTypeTransferStatement` at fixed
realization data. Unfolding the weights, trace and Frobenius
restriction in the indicated formulas preserves those conclusions.
