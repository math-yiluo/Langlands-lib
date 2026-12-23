# Local expansion from factorization of orbital integrals

Arthur, *A stable trace formula III*, §5, Corollary 5.2, pp. 71–73, uses local components preserving cuspidality and instability. This module derives sufficient conditions for the expansion of `RowElimination` directly from component covers and factorization of orbital rows. The purpose is to keep the simultaneous orbital kernel condition on a finite **sum** of products.

## A single piece

At place $v$ write $X$ for a local piece, for instance one height, and $e$ for an operator into $X$. Let $\sigma$ be a set of local linear functionals. `FactorsOn` requires each global row to vanish upon substitution of any $y\in X$ at $v$, or to be of the form $\tau(y)a(f)$ on such substitutions, with $\tau\in\sigma$. In the latter case each function $\varphi(e(f_v))a(f)$, $\varphi\in\sigma$, must be a linear combination of the original global rows evaluated on $p(f)$.

`OrbitalPiece` requires this factorization and two subspaces $C,N\subset X$. The intended meanings are local cuspidality and local instability within $X$. The hypotheses are as follows.

* Replacing $f_v$ by $y\in X$ preserves the product constraint $P$ provided $e(f_v)\in C$ implies $y\in C$.
* The common kernel in $X$ of $\sigma$ equals $N$. The functionals of $\sigma$ vanishing on $C$ detect membership in $C+N$ in the sense that joint vanishing implies membership.
* Each of $X,C,N,C\cap N$ has a `ComponentCover` for the given local kernel $K$ and family of parabolic subspaces. Thus each space is spanned by its intersection with $K$ and the parabolic subspaces contained in it.

## Proof

For a coefficient $\varphi e$ and a subspace $A\subset X$, the row condition holds when $\varphi\in\sigma$, by multiplying the factorization by $\varphi(e(f_v))$. It also holds for **any** $\varphi$ if $A\subset N$, since all substituted rows are zero. To preserve the product constraint it suffices that $\varphi$ vanish on $C$ or that $A\subset C$.

Let $L$ annihilate admissible replacement pairs as in `Interpolation.Crosses`. For each covered space $J$, these observations give $\varphi(e(Ly))=0$ on the generating subspaces whenever $\varphi\in\sigma$ or $J\subset N$, and also $\varphi$ vanishes on $C$ or $J\subset C$. Linearity extends this to $J$. Taking $J=X,C,N,C\cap N$ in order gives the four images $C+N,N,C,0$ as upper bounds for $eL$. The last two bounds use algebraic dual separation. This proves `OrbitalPiece.crosses`.

`localExpansion_of_pieces` now applies the splitting and trace argument of `RowComponents` and `RowInterpolation`, assuming that on each finite list of allowed factors a finite sum of the piece operators equals the identity. The factorization, detection and component hypotheses remain to be checked in any application to specific Hecke spaces.
