# Parity of invariant Gram matrices of an irreducible parameter

`Langlands.Endoscopy.Parameter.InvariantGramParityStatement` is the matrix
computation that attaches a twisted endoscopic datum of $\mathrm{GL}(N)$ to a
twisted centralizer element of an irreducible conjugate-self-dual parameter. It
covers both the self-dual case ($E=F$) and the conjugate-self-dual case
($E/F$ quadratic).

## Statement

Let $\Gamma$ be a group with conjugation data $D$ (`ConjugationData`). Here
$c(x)=w^{-1}xw$ and $d=w^2$ for a lift $w$, and $D$ is `ConjugationData.untwisted`
in the self-dual case. Let $\rho:\Gamma\to\mathrm{GL}_N(\mathbb C)$ be such that
`matrixObject ρ` is irreducible. Let $A\in\mathrm{GL}_N(\mathbb C)$ satisfy the
first equation of Mok (2.2.6):

$$
{}^t\rho(c(g))\,A\,\rho(g)=A\qquad(g\in\Gamma).
$$

The statement asserts that some $\varepsilon$ has all three of the following
properties:

* `HasParity D ρ ε` holds. In particular $\varepsilon=\pm1$.
* The same matrix $A$ satisfies the second equation of (2.2.6),
  ${}^tA=\varepsilon\,A\,\rho(d)$.
* Every $\delta$ with `HasParity D ρ δ` equals $\varepsilon$.

For an irreducible $\rho$, the invariance equation alone therefore forces the
parity equation for the same Gram matrix, with a sign that does not depend on
$A$. For $E=F$ this is the computation of Arthur, §1.2, p. 7: Schur's lemma
makes ${}^tA_i=c_iA_i$ with $c_i^2=1$ for an irreducible self-dual
constituent $r_i$.

## Relation to twisted endoscopic data

Take $E=F$, untwisted conjugation data, and a parameter $\phi$ of
$\mathrm{GL}(N)$. Arthur, §1.2, pp. 9–12, writes
$\theta(x)={}^tx^{-1}$. A twisted endoscopic datum $(G,s,\xi)$ of
$\widetilde G(N)$ has $s=s_0\rtimes\theta$ semisimple, and $\widehat G$ is
the connected centralizer of $s$ in $\mathrm{GL}(N,\mathbb C)$. The centralizer
condition $gs_0=s_0\theta(g)$ reads $s_0^{-1}gs_0={}^tg^{-1}$, that is

$$
{}^tg\,A\,g=A,\qquad A=s_0^{-1}.
$$

So the image of $\phi$ lies in the full centralizer of $s$ exactly when
$A=s_0^{-1}$ satisfies the hypothesis above for $\rho=\phi$. Moreover

$$
s^2=s_0\,\theta(s_0)=A^{-1}\,{}^tA .
$$

For irreducible $\phi$ the statement gives ${}^tA=\varepsilon A$. Hence $s^2$
is the central element $\varepsilon$. The full centralizer of $s$ is
$\mathrm{O}(A,\mathbb C)$ for $\varepsilon=1$ and $\mathrm{Sp}(A,\mathbb C)$ for
$\varepsilon=-1$. The datum is therefore simple in the sense of Arthur's
$\widetilde{\mathcal E}_{\rm sim}(N)$ (p. 12), with $N_S=0$ or $N_O=0$
according to $\varepsilon$. By uniqueness of $\varepsilon$, every twisted
centralizer element of $\phi$ gives the same type. Neither of the other kinds
of data can arise from an irreducible $\phi$:

* For Arthur's composite datum $s=J_{O,S}^{-1}\rtimes\theta$ with
  $N_O,N_S>0$, $s^2$ is $1$ on the orthogonal block and $-1$ on the
  symplectic block, so it is not central.
* A nonelliptic datum is a Levi subdatum of an elliptic datum (Mok §2.4,
  p. 20). The image of its $L$-embedding preserves a proper decomposition
  of $\mathbb C^N$ given by its general linear blocks, so it contains no
  irreducible $\phi$.

In the orthogonal case the quadratic character of the datum is
$\eta=\det\phi$ (Arthur, p. 10). For $N=2$ it is nontrivial, since an
irreducible two-dimensional $\phi$ does not have image in the torus
$\mathrm{SO}(2,\mathbb C)$. This agrees with the ellipticity condition
$\eta\neq1$ for $N_O=2$ on p. 12.

The pinned automorphisms $\mathrm{Int}(J)\circ\theta$ and
$\mathrm{Int}(\widetilde J)\circ\theta$ of (1.2.1) are realized by $J\theta$
and $\widetilde J\theta$ in $\mathrm{GL}(N,\mathbb C)\rtimes\langle\theta\rangle$.
Writing $s=s_0'\rtimes\mathrm{Int}(J)\theta$ only changes the coordinate:
$s_0=s_0'J$, and the twisted centralizer elements $s$ are the same. Arthur's
datum attached to an elliptic $r$ is $s=J_{O,S}^{-1}\rtimes\theta$ (p. 11).
In the formula above it has $A=J_{O,S}$, the sum of a symmetric and a
skew-symmetric block.

In the unitary case, Mok §2.2, pp. 11–13, defines conjugate self-duality with
parity $\eta$ by (2.2.4)–(2.2.5), with matrix form (2.2.6). The proof of
Lemma 2.2.1 produces the Gram matrix $A=\Phi_NC^{-1}$ of an $L$-parameter
$\phi$ of $U(N)$ from $\phi(w_c)=C\rtimes w_c$ ((2.2.7)–(2.2.8)). By that lemma
the parameters factoring through the simple datum $(U_{E/F}(N),\xi_{\chi_\kappa})$
are those of parity $(-1)^{N-1}\kappa$ (Mok §2.4, p. 21). The present statement
shows that an irreducible $\rho$ has exactly one parity. So exactly one of the
two simple data $\kappa=\pm1$ admits it.

The Lean statement concerns only the Gram matrix equations. It does not define
endoscopic data, $L$-groups or the dictionary $s\leftrightarrow A$ above.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations*, §1.2,
  pp. 7–12, especially p. 7 and (1.2.1)–(1.2.3).
* C. P. Mok, arXiv:1206.0882v5, §2.2, (2.2.4)–(2.2.8) and Lemma 2.2.1,
  pp. 11–13, and §2.4, pp. 19–21.
* `IsInvariantPairing.proportional` and `HasParity.unique` in
  `Langlands.Endoscopy.Parameter.ParityUniqueness` give Schur's lemma for
  invariant pairings and the uniqueness of parity.
