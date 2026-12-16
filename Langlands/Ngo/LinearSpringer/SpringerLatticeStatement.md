# Points of the linear affine Springer fibre as lattices over the spectral order

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.6.1, printed p. 46, for $G=\mathrm{GL}(r)$: the $\bar k$-points of
the affine Springer fibre $M_{\bar v}(a)$ are the $B$-lattices in $E$, and the
$\bar k$-points of its regular part $M^{\mathrm{reg}}_{\bar v}(a)$ are the
$B$-lattices that are free $B$-modules. Here $B=\bar{\mathcal O}[x]/P(a,x)$
and $E=B\otimes\bar F$, for the characteristic polynomial of §3.6, printed
p. 45. Ngô writes it $P(a,t)$; here its variable is $x$, and $t$ is the
parameter of the disc.

## Statement

`Langlands.Ngo.LinearSpringer.SpringerLatticeStatement` concerns a field $K$,
a size $n$ and a matrix $\gamma$ over $K[[t]]$ whose reduction modulo $t$ is
regular (`IsRegularMatrix (reduction γ)`). Write $P$ for the characteristic
polynomial `γ.charpoly` and $E$ for `E P`. The statement asserts:

1. there is a $K((t))$-linear isomorphism $\varphi:K((t))^n\to E$ with
   `Intertwines P γ φ`, that is $\varphi(\gamma v)=x\,\varphi(v)$;
2. for every such $\varphi$ and every $g\in\mathrm{GL}_n(K((t)))$, the coset of
   $g$ lies in `springerPoints γ` if and only if
   $\varphi(g\,K[[t]]^n)$ is a $B$-lattice (`IsBLattice`);
3. every $B$-lattice in $E$ is $\varphi(g\,K[[t]]^n)$ for some $g$;
4. the coset of $g$ lies in `regularSpringerPoints γ` if and only if
   $\varphi(g\,K[[t]]^n)=B\,e$ for a unit $e$ of $E$ (`orderMultiple`).

Together with `GrassmannianLatticeStatement`, by which $g\,K[[t]]^n$
determines the coset of $g$, items 2 and 3 give a bijection from
`springerPoints γ` onto the $B$-lattices in $E$. Item 4 identifies the regular
part with the lattices $B\,e$. These are the free $B$-lattices: a $B$-lattice
that is free over $B$ has rank one, because $B$ and the lattice both have rank
$n$ over $K[[t]]$, and a generator $e$ is a unit because $B\,e$ spans $E$.

## Relation to the source

Ngô takes $\gamma=\gamma_0=\epsilon(a)$, the Kostant section, whose reduction is
regular. The statement allows any $\gamma$ with regular reduction, and it puts
no hypothesis on $K$ or on the separability of $P$; Ngô's standing
hypotheses $r<p$ and $a\in\mathfrak c^\heartsuit$ are not needed for these
identifications. The field $K$ plays the role of $\bar k$.

## Mathematical justification

Since $\gamma$ has regular reduction, `Langlands.RegularMatrixCyclicStatement`
gives a cyclic vector modulo $t$. By Nakayama's lemma $K[[t]]^n$ is then a
cyclic module over $K[[t]][\gamma]$. By the Cayley–Hamilton theorem it is a
quotient of $B$, and it is isomorphic to $B$ because both are free of rank $n$
over $K[[t]]$. Inverting $t$ gives $\varphi$. The lattice $g\,K[[t]]^n$ is
stable under $\gamma$ exactly when $g^{-1}\gamma g$ is integral, and $B$ is
generated over $K[[t]]$ by the root. The regular part follows in the same way
from Nakayama's lemma applied to $g^{-1}\gamma g$.
