# Cancelling the central component factors

`deltaFacts` proves [DeltaStatement](Delta.md) for the [matrix groups](Geometry.md)
of an elliptic datum with [global coordinates](Global.md). Write
\[
 U=Z(\widehat G)^\Gamma,\qquad V=Z(\widehat H)^\Gamma,\qquad
 N=U^0,\qquad T=N\cap Z(\widehat H),\qquad C=U\cap V.
\]
For a subgroup $S$ write $c(S)=[S:S^0]$. The proof uses the indices of
these subgroups in their complex topology. In particular, `Delta.neutral_eq`
identifies the image of the identity component of the subtype with the
component of $1$ in the corresponding subset. Pulling the image back along
the injective inclusion gives `Delta.neutral_relIndex`, the formula
$c(S)=\texttt{(neutral S).relIndex S}$.

## The two intersections

An element of $U$ commutes with the entire ambient extension, hence with
the endoscopic extension. Consequently $U\cap\widehat H=C$ and $T=N\cap V$.
Conversely, an element of $V$ central in $\widehat G$ belongs to $U$.
Indeed, for $x$ over $w$, the section $s_W$ from `D.split` gives
$x=(x s_W(w)^{-1})s_W(w)$. The first factor belongs to $\widehat G$ and
the second to the endoscopic extension, so the element commutes with both.

Ellipticity puts $V^0$ in $Z(\widehat G)$. The converse just proved
places it in $U$, and connectedness places it in $N$. Thus
$V^0\subseteq T\subseteq V$, giving $T^0=V^0$ by connectedness again.

`Delta.fixedG_le_outKernel` also checks the automorphism condition. For
$x\in U$, the twist compatibility of the global coordinates puts
$y=\widehat\theta(x^{-1})$ in $Z(\widehat G)$. Moving $y$ past the
$\widehat G$ factor of the twisted element $\tilde s$ gives
$x\tilde s x^{-1}=xy\tilde s$. Thus the multiplier is central. Conjugation
by $x$ fixes the endoscopic extension pointwise and acts on $\widehat H$
by the inner automorphism of $1$.

## Three index identities

Put $R=\widehat H N$, $B=\widehat H U$, $q=[V:T]$, $i=[C:T]$,
$b=[V:C]$ and $r=[B:R]$. The three natural-number identities used by
`Delta.cancel_indices` are
\[
 c(V)=c(T)q,\qquad c(U)=ir,\qquad q=ib.
\]
The first and third follow by multiplicativity along
$V^0=T^0\subseteq T\subseteq V$ and $T\subseteq C\subseteq V$
(`Delta.factor_fixedH` and `Delta.factor_overlap_index`).

For the middle identity, `Delta.index_product` uses centrality of $U$ in
$B$. The subgroup joins are products, and $R\cap U=CN$ since
$hn\in U$ with $h\in\widehat H$ and $n\in N$ forces $h\in C$.
The second isomorphism theorem inside the relevant normalizers gives
\[
 [R\cap U:N]=[C:C\cap N]=i,\qquad [U:R\cap U]=[B:R]=r.
\]
Multiplication along $N\subseteq R\cap U\subseteq U$ yields
`Delta.factor_fixedG`.

The [proof of the fixed centre coordinates formula](FixedCoordinatesProof.md)
gives $c(U),c(V)>0$ via `fixedCoordinates`.
The products above therefore have positive factors, including $c(T)$,
$b$ and $r$. This rules out the value zero that `relIndex` assigns to an
infinite coset space. Cancelling first $c(T)$ and then $i$ in $\mathbb Q$
gives both rewritings
\[
 \delta=c(U)c(V)^{-1}c(T)=\frac{c(U)}{q}=\frac{r}{b}.
\]

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2 (2016), VI.6.2, printed pp. 706–707, from the definition of
$\delta$ through the identification of $R\cap U$.
The intermediate display just after the ellipticity argument on p. 706
prints $Z(\widehat H)$ in the numerator of the quotient on the right.
The next expression for $\delta$ and both exact sequences use the fixed
centre $V$, as does the calculation above.

Source `moeglin-waldspurger-2016-twisted-stabilization-2`, PDF pp. 146–147,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
