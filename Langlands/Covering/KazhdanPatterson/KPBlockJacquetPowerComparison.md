# Power comparison for a coarse metaplectic tensor product

Let \(B\) be a nonempty block shape of the positive rank \(r\). For a family of
cover cocycles \(K_s\), a multiplicative pairing \(H\) with values in \(\mu_n(F)\),
and an integer \(c\), write \(G_s\) for the corresponding determinant-twisted covers.
Let \(L_B\) be the covered Levi, \(Z_B\) its ambient centre, and \(N_B\) its
covered determinant-power subgroup. In the product \(\widehat G\) of the full block
covers, let \(\widehat Z\) consist of tuples of central elements and let
\(\widehat N\) consist of tuples whose block determinants are \(n\)-th powers.
Given the cocycle comparison data for \(B\), `coarseLeviPowerMap` is the assembly
homomorphism \(\varphi_B:\widehat N\to L_B\). It passes through the local ambient
power presentation, whose surjectivity gives \(\varphi_B(\widehat N)=N_B\).

For the power comparison, \(F\) is a non-archimedean local field in which the image
of \(n\) is nonzero. Assume the Kazhdan–Patterson torus law for the family of
covers and that \(H\) is skew-symmetric with radical the \(n\)-th powers. Use the
supplied local split topologies and a faithful coefficient character. Let \(A\)
be the external tensor product of irreducible genuine smooth representations of
the full block covers, and let \(\tau\) be their genuine metaplectic tensor product
on \(L_B\) for the specified ambient central character and comparison data.
`exists_piRepresentation_equiv_coarseLeviPowerMap` gives an integer \(k>0\)
and the identities
\[
  (\tau\circ\varphi_B)^k\simeq(A|_{\widehat N})^{[L_B:Z_BN_B]},
  \qquad k^2=[L_B:Z_BN_B]\,[\widehat G:\widehat Z\widehat N].
\]
Here the powers are finite products of complex representations of \(\widehat N\).

The theorem `nonempty_equiv_twist_blockExternal` applies to the external
product of any genuine smooth block representations under the same field,
torus law and radical hypotheses. It gives an isomorphism with each twist
by a character trivial on \(\widehat Z\widehat N\).

The proof uses scalar lifts and `commutator_scalar_lift` to realize twists of the
block representations by conjugation. In a block of size \(s\), the characters
from these lifts evaluate on determinant \(d\) through
\(H(\mu,d)^{s(2c+1)-1}\) and the faithful coefficient character. If they all take
the value one at a given block element, the radical condition
makes \(d^{s(2c+1)-1}\) an \(n\)-th power. The lift of the scalar \(d^{2c+1}\)
is then central by `cover_mem_center_iff_scalar_power`. Dividing by that lift
leaves a block element with determinant an \(n\)-th power. Thus the product of
the character families separates \(\widehat G/(\widehat Z\widehat N)\), giving the
required twist invariance on \(\widehat G\). Countable-dimensional Schur's lemma
and the restriction endomorphism formula give
\(\dim\operatorname{End}_{\widehat N}(A|_{\widehat N})=[\widehat G:\widehat Z\widehat N]\).

The intertwiner in the definition of the metaplectic tensor product pulls back
to \(\widehat N\). At a tuple mapping into \(Z_B\), each block entry is central.
Comparing the two scalar actions through a nonzero value of the intertwiner
gives compatibility with the central character and hence trivial action of the
kernel of \(\varphi_B\). The block lift respects conjugation and generates
\(L_B\) up to \(Z_B\). The local-field power-index results give finite index of
\(\widehat N\) and \(N_B\). Clifford descent uses these facts, the irreducibility
of \(A\) and \(\tau\), and the coarse Levi twist criterion to obtain the power
equivalence. Since the representation on the right is nonzero, \(k>0\).
The dimension of the endomorphism space of \(\tau\circ\varphi_B\) is
\([L_B:Z_BN_B]\) by the Clifford restriction formula. Comparing the endomorphism
dimensions of the equivalent powers and cancelling the positive coarse index
gives the formula for \(k^2\).
