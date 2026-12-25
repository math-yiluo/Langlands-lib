# Proof of the compact averaging lemma on an orbit

`Langlands.Endoscopy.Weighted.Unramified.raoOrbit` proves
[`RaoOrbitStatement`](RaoOrbit.md). The notation is that of the
statement: $M$ is a second countable locally compact Hausdorff group with a
left and right invariant Haar measure $dm$, $Y$ is a Hausdorff topological
twisted space for $M$, $A=M_p$ is the full stabilizer of $p\in Y$ for
conjugation $y\mapsto g^{-1}yg$ (`TwistedSpace.conj`), and $m$ is an
orbit measure for $dm$ and $A$. Further $M=QL$ with $Q$ closed and $L$
compact, $dl$ is a Haar measure on $L$, $\nu$ is a nonzero sigma finite
measure on $E$ finite on compact sets, $\xi:E\to Y$ is a closed embedding
with values almost everywhere in the orbit of $p$, and
$\sigma=\xi_*\nu$ satisfies `OrbitCovariance`. The proof computes no value
of the scalar $c$.

## Orbit representatives

The lemma `RaoOrbit.continuous_conj` shows that $(g,y)\mapsto g^{-1}yg$
is jointly continuous, since it is built from the two continuous actions
of a topological twisted space. In particular the orbit map
$o(g)=g^{-1}pg$ is continuous. As $M$ is second countable, locally compact
and Hausdorff, hence σ-compact,
`Langlands.Global.WeilSiegel.exists_measurable_orbit_section` gives a
measurable $s:Y\to M$ with $o(s(y))=y$ for every $y$ in the orbit. The
proof takes $r=s\circ\xi$. It is measurable, and
$r(x)^{-1}p\,r(x)=\xi(x)$ for almost every $x$ because $\xi(x)$ lies in
the orbit for almost every $x$.

## The compact average on $Y$

Put $b(x,l)=l^{-1}\xi(x)l$ on $E\times L$ and $N=b_*(\nu\otimes dl)$.
The map $b$ is measurable for the product σ-algebra since $L$ is second
countable. The measure $dl$ is finite because $L$ is compact, so Tonelli's
theorem and the change of variables along $\xi$ give, for every
measurable $f\ge 0$ on $Y$,
$$
  \int_Y f\,dN=\int_L\int_Y f(l^{-1}yl)\,d\sigma(y)\,dl .
$$

**Invariance under conjugation.** Fix $f$ and set
$\varphi(g)=\int_Y f(g^{-1}yg)\,d\sigma(y)$. It is measurable, by joint
measurability of conjugation on $M\times Y$ (here $M$ is second countable).
For $q\in Q$ one has $(qg)^{-1}y(qg)=g^{-1}(q^{-1}yq)g$, so
`OrbitCovariance` gives
$$
  \varphi(qg)=\int_Y f(g^{-1}yg)\,d\big((y\mapsto q^{-1}yq)_*\sigma\big)
  =\Delta_Q(q)\,\varphi(g).
$$
Apply `CompactFactorization.lintegral_compact_mul_right_of_modular_hom`
to the inclusion of $Q$, a closed embedding, to the compact subgroup $L$
and to the right invariant Haar measure $dm$:
$\int_L\varphi(lg)\,dl=\int_L\varphi(l)\,dl$ for every $g\in M$. By the
displayed formula applied to $y\mapsto f(g^{-1}yg)$ and the identity
$g^{-1}(l^{-1}yl)g=(lg)^{-1}y(lg)$,
$$
  \int_Y f(g^{-1}yg)\,dN(y)=\int_L\varphi(lg)\,dl
  =\int_L\varphi(l)\,dl=\int_Y f\,dN .
$$
Hence conjugation by any $g\in M$ preserves $N$.

**Finiteness on compact sets.** Let $K\subseteq Y$ be compact. If
$l^{-1}\xi(x)l\in K$ then $\xi(x)$ lies in the compact set
$D=\{l'^{-1}yl' : l'\in L,\ y\in K\}$, taking $l'=l^{-1}$. Thus
$b^{-1}(K)\subseteq\xi^{-1}(D)\times L$. The set $\xi^{-1}(D)$ is compact
because $\xi$ is a closed embedding, so
$N(K)\le\nu(\xi^{-1}(D))\,dl(L)<\infty$.

## Passage to the quotient by the full stabilizer

Let $e:A\backslash M\to Y$, $Ag\mapsto g^{-1}pg$, be the map
`TwistedSpace.orbitFunction p id`. It is continuous because the quotient
map is a quotient map, and injective by `RaoOrbit.orbit_injective`: if
$a^{-1}pa=b^{-1}pb$ then $ba^{-1}$ fixes $p$, so $ba^{-1}\in A$. This uses
that $A$ is the full stabilizer. The quotient $A\backslash M$ is locally
compact, Hausdorff (as $A$ is closed) and second countable, hence
σ-compact. By `RaoOrbit.measurableEmbedding_of_continuous_injective`, a
continuous injection of a σ-compact space into a Hausdorff space maps each
Borel set to a countable union of images of Borel sets under closed
embeddings of compact pieces, so $e$ is a measurable embedding.

The measure $N$ is carried by the image of $e$: if $\xi(x)=a^{-1}pa$
then $l^{-1}\xi(x)l=e(A\,al)$, and the remaining pairs $(x,l)$ lie in a
product of a $\nu$-null set with $L$. Let $N'$ be the pullback of $N$
along $e$. Then $e_*N'=N$. The measure $N'$ is finite on compact sets,
hence regular on the second countable locally compact Hausdorff space
$A\backslash M$. It is nonzero because $N(Y)=\nu(E)\,dl(L)$ and both
factors are nonzero, the second since a Haar measure charges the nonempty
open set $L$. It is invariant under every right translation $R_g$: the
identity $e\circ R_g=(y\mapsto g^{-1}yg)\circ e$, invariance of $N$ under
conjugation and injectivity of $e_*$ on measures give $(R_g)_*N'=N'$.

## The scalar

The quotient measure $m.\nu$ is nonzero, regular and right invariant by
the compatibility fields of `OrbitMeasure`, and the Haar measure on the
closed, hence second countable locally compact, subgroup $A$ is regular.
`QuotientIntegration.exists_pos_smul_eq_of_rightInvariant_quotient`
gives a real $c>0$ with $m.\nu=c\,N'$.

Finally let $\Phi(x,l)=A\,r(x)l$. Then
$e(\Phi(x,l))=(r(x)l)^{-1}p\,(r(x)l)=l^{-1}\xi(x)l=b(x,l)$ for almost
every $(x,l)$, by the property of $r$. Hence
$e_*\Phi_*(\nu\otimes dl)=b_*(\nu\otimes dl)=N=e_*N'$, and injectivity of
$e_*$ gives $\Phi_*(\nu\otimes dl)=N'$. Therefore
$$
  \Phi_*(\nu\otimes c\,dl)=c\,\Phi_*(\nu\otimes dl)=c\,N'=m.\nu ,
$$
which, with the measurability of $\Phi$, is the measure preserving
property asserted by the statement.
