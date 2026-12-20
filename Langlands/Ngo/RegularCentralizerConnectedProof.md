# Connected regular centralizers from component surjectivity

`Langlands.Ngo.regularCentralizerConnected` proves
[`RegularCentralizerConnectedStatement`](RegularCentralizerConnected.md):
the factorization and pullback identities of the canonical centre map
\(Z_C\to\epsilon^*I\) for every family \(\epsilon:C\to\mathfrak g\), and,
when the centre \(Z\) is connected, the connectedness of the stabilizer
\(I_{\epsilon(a)}\) and of the geometric fibre of \(\epsilon^*I\) at every
geometric point \(a\) of \(C\) where the stabilizer has dimension equal to the
rank. This is the conclusion of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS 111 (2010), §2.3, Proposition 2.3.1, printed p. 32.

The proof is a deduction from two results of the Library:
[`stabilizerCenter`](../GroupScheme/StabilizerCenterProof.md), which proves
`StabilizerCenterStatement`, and
[`regularCentralizerComponents`](RegularCentralizerComponentsProof.md), which
proves `RegularCentralizerComponentsStatement` (Ngô, Corollary 2.3.2).

## The centre map

Let \(G\) be an affine group over \(k\) and \(b\) an action on the Lie scheme
satisfying `Lie.RepresentsAdjoint`. The first component of
`regularCentralizerComponents G b` is the inclusion `center G ≤ b.kernel`,
which the statement also asks for; the same inclusion is used in all the
remaining steps.

Fix a centre representative \(z:Z\to G\) and a family
\(\epsilon:C\to\mathfrak g\). The map `centerToRegularCentralizer b ε z hz hb`
is by definition `centerToFibre b ε z hz hb`, and `fibreInclusion b ε` is
`fibreHom b ε.left ε.w`. Applying `stabilizerCenter` to the point \(\epsilon\)
gives two facts:

- a morphism \(f:Z_C\to\epsilon^*I\) satisfies
  \(f\circ i_\epsilon=z_C\) exactly when it is the centre map; the reverse
  direction applied to the centre map itself is the factorization identity;
- for every \(a:T\to C\), the pullback of the centre map along \(a\),
  followed by the comparison \(a^*\epsilon^*I\cong(\epsilon\circ a)^*I\), equals
  the comparison \(a^*Z_C\cong Z_T\) followed by the centre map for
  \(\epsilon\circ a\). This is the pullback identity of the statement verbatim.

## Connectedness of the centre after field extension

The auxiliary lemma `center_connected_baseChange` shows that a connected
group scheme \(Z\) over \(k\) remains connected after base change to any field
extension \(K\). The unit of \(Z\) is a \(k\)-rational section of the structure
map, so `geometricallyConnected_of_connected_section` shows that \(Z\) is
geometrically connected; no finiteness, smoothness or reducedness of \(Z\) is
needed. Geometric connectedness applied to the pullback square along
`algebraBaseMap k K` gives connectedness of \(Z_K\).

## Connectedness of the stabilizer

The auxiliary lemma `connected_of_component_surjection` is topological: if
\(X\) is connected and \(f:\pi_0(X)\to\pi_0(Y)\) is surjective, then \(Y\) is
connected. Indeed \(\pi_0(X)\) is a point, so \(\pi_0(Y)\) is a subsingleton;
\(X\) is nonempty, so the component \(f([x])\) has a point \(y\), and every
point of \(Y\) lies in the component of \(y\).

Now suppose \(Z\) is connected, let \(K\) be algebraically closed and let
\(a\) be a \(K\)-point of \(C\). Apply `regularCentralizerComponents` to the
geometric point \(a\circ\epsilon\) of the Lie scheme. It gives, for a split
pinning over \(k\) or over \(K\) in good characteristic, that whenever
\(\dim I_{\epsilon(a)}\) equals the rank of the character lattice of the
pinned torus, the map `centerToFibreComponents` from the components of
\(Z_K\) to those of \(I_{\epsilon(a)}\) is surjective. Since \(Z_K\) is
connected, `connected_of_component_surjection` shows that
\(I_{\epsilon(a)}=\) `fibreGroup b (a ≫ ε)` is connected.

## The geometric fibre of the family group

The geometric fibre of \(\epsilon^*I\) at \(a\) is the iterated pullback
\(a^*\epsilon^*I\). The comparison `pullbackComparison ε.left a.left (a ≫ ε).left rfl`
is an isomorphism of group schemes \(a^*\epsilon^*I\cong(\epsilon\circ a)^*I\).
Forgetting the group structure and the structure map gives an isomorphism of
schemes, hence a homeomorphism of the underlying spaces
(`Scheme.homeoOfIso`), along which connectedness is transported.

Both conclusions thus follow from one surjectivity, and the two pinning
alternatives of the statement are discharged by the corresponding two
alternatives of `RegularCentralizerComponentsStatement`, with the same rank
and the same dimension hypothesis.

## Comparison with Ngô

Ngô proves Proposition 2.3.1 first, from Springer's theorem for regular
nilpotent elements and the Jordan decomposition, and then deduces
Corollary 2.3.2 by applying it to the adjoint group, using the exact sequence
\(1\to Z_G\to I_x\to I^{\mathrm{ad}}_x\to 1\). The Library reverses this order:
the surjectivity of Corollary 2.3.2 is proved directly in
`regularCentralizerComponents`, from the chains of connected families of
`regularCentralizerPaths`, and the proposition is deduced from it here. The
deduction uses only that a connected centre with a rational point stays
connected over the algebraically closed field.
