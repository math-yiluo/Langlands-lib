# Affine equivariance for the normalizer over the maximal unramified field

`UnramifiedNormalizerAffineStatement` takes building data \(A\) of \(G\)
and \(B\) of \(H\) over \(K = F^{\mathrm{ur}}\). Its hypotheses are:

- \(\varphi : G \to H\) is a group homomorphism, \(h \in H(K)\), and
  \(f : S_A \to S_B\) is a torus homomorphism between the maximal split
  tori of the two building data. The factorization
  \(h\, f(s)\, h^{-1} = \varphi(s)\) holds as morphisms of group schemes
  on \(S_A\). The normalizer acts on the ambient building through this
  same \(\varphi\).
- \(L\) is the map of real cocharacters modulo the root annihilators
  induced by \(f\), and \(L\) is injective. No injectivity is required of
  \(f\) itself.
- \(P(t) = h \cdot (L(t) + x)\) parametrizes a translated slice. For a
  function \(D\) on the normalizer of \(S_A\), the action through
  \(\varphi\) has the form
  \(\varphi(n) \cdot P(t) = P(D(n) + w(n)\, t)\), where \(w(n)\) is the
  action of \(n\) on the source translation space.

The conclusion is an injective affine map \(a\) from the source apartment
to the ambient apartment, with linear part \(L\). The translated map
\(y \mapsto h \cdot a(y)\) is equivariant for the normalizer acting
through \(\varphi\), and its image is the original slice.

The factorization through the same \(\varphi\) cannot be omitted. In split
\(\mathrm{SL}_2\), let both apartments be that of the diagonal torus, with
\(h = 1\) and \(f\) the identity, and let \(\varphi\) be conjugation by a
representative of the nontrivial Weyl element. The action through
\(\varphi\) has the usual Weyl derivative but reverses the translation of a
diagonal uniformizer point. No affine map with identity linear part
intertwines the two actions.

Compare the displacement cocycles on the slice and the source apartment.
The difference vanishes on centralizer elements obtained by evaluating
cocharacters at a uniformizer, by the negative-order translation
formula. It also vanishes on the centralizer's character-valuation
kernel. This subgroup has algebraically bounded image in the ambient
group and hence bounded orbits in the building. A nonzero translation
of the slice would give distances growing linearly under powers.

Restriction of rational characters to the split component of the
centralizer is injective with finite-index image. The perfect lattice
pairing then expresses a positive power of any centralizer point as a
uniformizer cocharacter point times an element of the valuation kernel.
The displacement difference is additive on the centralizer, so it
vanishes on the whole centralizer. It descends to the finite relative
Weyl quotient. Averaging gives a correction to the origin and thereby
the required affine map.

The translation formula for points obtained from cocharacters at a
uniformizer is Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), Axiom 4.1.4 (A 1), printed pp. 158–159. The proof of Proposition
12.4.6, printed pp. 447–448 (PDF pp. 478–479), verifies it on the fixed
slice. Proposition 4.4.3 gives the equivariant affine comparison of two
affine spaces satisfying (A 1). Proposition 14.4.1(1) applies that
comparison to an invariant torus slice.
