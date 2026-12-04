# The standard simple intertwiner at a trivial root character

`KPRankOneIdentityResidueStatement` states Kazhdan–Patterson Lemma I.2.5
together with the residue expansion established in its proof. The
composition scalar is the full finite sum produced by that expansion,
not the single term printed in the source. The last section explains the
difference.

Let \(F\) be nonarchimedean local with a primitive \(n\)-th root of unity,
\(n\geq1\) and positive rank. Use the actual parameter-\(c\) cover from
the central Steinberg kernel and its homomorphism to \(\mu_n(F)\) with
root defects \(H(x,y)^{-1}\), where \(H\) is the arithmetic Hilbert symbol
or its inverse. Use the supplied diagonal law, local splitting and a
continuous genuine inducing datum \(P\), with faithful coefficient
character \(\varepsilon\), maximal abelian inducing group \(S\) in the
covered torus and character \(\omega'\) on \(S\).

Let \(s\) be a simple reflection with adjacent positions \(i,i+1\), and
choose a lift \(g\) of its permutation matrix. Assume that the associated
root power character \(\omega_\alpha^n\) is trivial. The Weyl pullback \(Q\)
has the same central character. If \(S'\) is the inducing group of \(Q\),
use the finite left coset space \((S\cap S')\backslash S\). The statement
provides a finite structure on it. Write \(A_0>0\) for its total invariant
mass and \(N\) for its number of cosets, so that each coset has mass
\(A_0/N\).

## The diagonal lifts

For \(\xi\in F^\times\) let
\[
 \gamma_\xi = g^{-1}\,\tilde u_\alpha(\xi)\,\tilde u_{-\alpha}(-\xi^{-1})\,
   \tilde u_\alpha(\xi),
\]
where \(\tilde u_{\pm\alpha}(t)\) is the \(n\)-th power of the section of
the root matrix with parameter \(t/n\), as in
`kpTransvectionPowerLift`. This is the diagonal factor in the rank-one
Gauss decomposition of \(g^{-1}\tilde u_\alpha(\xi)\): the two unipotent
factors are removed through the lifts of the two opposite root groups.
The theorem `projection_kpSimpleResidueChangeLift` shows that
\(\gamma_\xi\) projects to the diagonal matrix with entries
\(-\xi^{-1},\xi\) in positions \(i,i+1\) and \(1\) elsewhere, the
projection of \(h_\alpha(\xi)\eta_0\) in the source.
`kpSimpleResidueTorusLift` records \(\gamma_\xi\) as an element of the
covered torus via the singleton Levi of that diagonal. Multiplying \(g\)
by a central coefficient rescales every \(\gamma_\xi\), and with them the
comparison operator and the standard operator, by reciprocal factors.

## Finite comparison

The proposition gives a choice of \(x\in F^\times\). For each \(A_0>0\) it
gives an intertwiner \(A_s:V(Q)\to V(P)\) whose scalar values are given,
with any coset representatives \(y\in S\), by
\[
 (A_s f)(z)= \frac{A_0}{N}|x|_F^{-1}\sum_y
      (\omega'(y)\delta_B(y)^{1/2})^{-1}f(\gamma_x^{-1}yz).
\]
The half modulus is the one used by the normalized Borel induction.

## Residue expansion of the regularized value

Choose a uniformizer \(\varpi\), an additive Haar measure on \(F\) with
mass \(m\) on \(\mathcal O_F\), and its normalization on the one-root
inversion subgroup. Let \(J_s:V(P)\to V(Q)\) be the value at the original
inducing datum of the pole-cleared standard integral, determined by
Laurent continuation. Write \(E(\chi)=L(\chi)^{-1}\), so that
\(E(|\cdot|_F)=1-q^{-1}\), and put \(\kappa=m\,n^{-1}|n|_F\). For every
finite set \(R\subset F^\times\) containing exactly one element of each
class of \(F^\times/(F^\times)^n\), the statement asserts
\[
 (J_s f)(z) = E(|\cdot|_F)\,\kappa\sum_{\xi\in R}|\xi|_F\,
   f(\gamma_\xi z).
\]
This is the equality on p. 66 before the comparison is applied. After
multiplication by \(E(\omega_\alpha^n)\) and specialization, the integral
over \(|t|_F\leq1\) disappears. The part with \(|t|_F>1\) splits along the
classes \(\xi\,(\mathcal O_F^\times)^n\varpi^{nk}\). In the presence of
primitive \(n\)-th roots, \((\mathcal O_F^\times)^n\) has index
\(n|n|_F^{-1}\) in \(\mathcal O_F^\times\), which produces the factor
\(\kappa\). Replacing \(\xi\) by \(\xi v^n\) changes \(\gamma_\xi\) by a
conjugate of the central power section of the coroot at \(v\). The root
power character is trivial on it, and the half modulus cancels
\(|v^n|_F\). Because the statement quantifies over every such \(R\), it
includes this independence of the representatives.

## Composition

With the same \(R\), the composition of the two intertwiners is
\[
 A_s\circ J_s
   = E(|\cdot|_F)\,\kappa\,A_0
     \Bigl(\sum_{\xi\in R,\ \gamma_\xi\gamma_x^{-1}\in S}
        \omega'(\gamma_\xi\gamma_x^{-1})\Bigr)\,\mathrm{id}_{V(P)}.
\]
The sum is formed in Lean with a membership conditional in the inducing
subgroup. It arises as follows. Put \(b_\xi=\gamma_\xi\gamma_x^{-1}\) and
substitute the residue expansion into the comparison. Let \(Z\) be the
center of the covered torus. It lies in \(S\cap S'\), and \(Z\backslash S\)
is finite because \(Z\) contains the lifts of all coordinatewise \(n\)-th
powers. The comparison summand is invariant under \(S\cap S'\), so its
average over \((S\cap S')\backslash S\) equals its average over
\(Z\backslash S\). The individual residue terms are only invariant under
\(Z\), which is why this replacement comes first. Moving \(y\in S\) past \(b_\xi\) produces the central
commutator, and the covariance of \(f\) cancels
\(\omega'(y)\delta_B(y)^{1/2}\). What remains for each \(\xi\) is the
average of the character \(y\mapsto\varepsilon([b_\xi,y])\) of
\(Z\backslash S\). By orthogonality of finite characters, this average is
\(1\) when \(b_\xi\) centralizes \(S\), equivalently \(b_\xi\in S\) since
\(S\) is maximal abelian, and \(0\) otherwise. For a surviving term,
\(b_\xi\) projects to the diagonal with entries \(x/\xi,\xi/x\), whose
half modulus \(|x/\xi|_F\) cancels \(|x|_F^{-1}|\xi|_F\).

The statement gives this scalar explicitly. It does not assert that the
sum is nonzero, and it does not evaluate it for particular inducing data.

## Relation to the printed lemma

On p. 66 the source keeps only the term \(\xi=x\) and states the scalar
\(m\,n^{-1}|n|_F A_0\) times the shifted Euler factor. Discarding the
other classes needs an argument that the printed proof does not give, and
in general it fails. Take the canonical tame double cover of
\(\mathrm{GL}_2(\mathbb Q_5)\) with \(c=0\), let \(S=S'\) be the preimage
of \(\Gamma\times\Gamma\) with \(\Gamma=\mathcal O_F^\times(F^\times)^2\),
take the character reading the coefficient of the source section, the
integral lift \(g\), \(m=1\) and \(x=1\). By Proposition I.2.4 the
pole-cleared operator acts on the normalized spherical vector by
\(1-5^{-1}\). The comparison takes that vector at the identity to a
value of absolute value \(A_0\), so the composition scalar has absolute
value \(\tfrac45A_0\). The single term would give \(\tfrac25A_0\). In the
full sum both unit square classes, represented by \(1\) and \(2\), satisfy
\(b_\xi\in S\). The residue expansion applied to the spherical vector
shows that each contributes \(1\), and the scalar is \(\tfrac45A_0\).
The corrections published in 1985 concern pp. 119–120 of the global
chapter and do not address this lemma.

The reciprocal factor \(E(|\cdot|_F)\) is nonzero. Dividing by it gives
the shifted Euler factor in the source's limit. Multiplying by the
conductor scale belongs to the further normalization of Theorem I.2.6.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See the diagonal lifts on p. 64 (PDF p. 31), the finite comparison
on p. 65 (PDF p. 32), Lemma I.2.5 and the residue expansion in its proof on
p. 66 (PDF p. 33), Proposition I.2.4 on p. 63 (PDF p. 30), and the
normalization on p. 67 (PDF p. 34).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
