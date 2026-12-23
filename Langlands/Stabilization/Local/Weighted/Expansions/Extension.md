# Transport through a change of distribution fibre

In *Stabilisation de la formule des traces tordue*, vol. 1, II.3.6,
pp. 286–289, Mœglin–Waldspurger descend $\rho_J$ and $\sigma_J$ to a
central character and compare different auxiliary extensions.
`ExtensionStatement` isolates the two linear calculations in that argument.
Fix compatible Haar coordinates, using a Haar measure on the central torus
to identify measure lines. Use common root coordinates after identifying
$U_J$ by pullback, with the same numerator set $S$, denominator $N$,
rank $n$, lattice $J$ and normalized absolute value as in `RationalSpace`.
The linear calculations work for every natural $N$. Its interpretation as
a denominator requires $N>0$.

## The ordinary square

Let $L:D_p\to D_q$ be a linear map of geometric fibres with orbital bases
$D_j,H_k$. Write $r,t$ for the two test restrictions. Suppose for every
$f$ on the target there is a test $g$ on the source such that
$(LD_j)(tf)=D_j(rg)$ for all $j$. Also suppose the class weights on each
$R\in\texttt{basesIn}(S,n,J)$ agree for $D_j$ and $H_k$ whenever $H_k$
occurs with nonzero coefficient in $LD_j$. No bijection of bases is needed.
`RhoTransportStatement` asserts that $L$ maps the source induction kernel
into the target one and that with $P=1\otimes\bar L$ on the tensor
quotients one has
$$ P\rho_{J,p}=\rho_{J,q}L. $$
When $L$ is onto this characterizes the descended map uniquely. This is the
square on p. 286, allowing linear combinations of generators with equal
weights, including changes by scalars.

## The recursive square

Let $l$ be the surjective restriction of $L$ to the stable fibres, using
stable rows $s,d$. Index the smaller terms by the same nonidentity
parameters on both sides, with the common weights from II.3.5(1) and
II.3.6(4). For the contributing parameters assume the inclusions of germ
spaces, the inclusions of the smaller induction kernels into the ambient
ones, and preservation of the smaller kernels by $L$. Suppose each smaller
coefficient $\sigma_i$ has a corresponding $\tau_i$ with
$(1\otimes\bar L_i)\sigma_i=\tau_i l$ **in its own quotient**.
`SigmaTransportStatement` asserts that $P\sigma_J=\Phi l$ with a unique
linear map $\Phi$. Its formula is
$$
 \Phi=\rho_{J,q}|_{D_q^{\rm st}}-
  \sum_{i\,{\rm contributing}} i_M(G,G'_i)\,(\iota_i\otimes\pi_i)\tau_i,
$$
where $\iota_i$ includes the germ space and $\pi_i$ projects the target
quotient. This uses the ordinary quotient as codomain, as on p. 287.

The statements require the indicated fibre maps, compatibility on tests,
and agreement of class weights. Constructing the maps for a central
extension or a change of auxiliary data, identifying germ spaces by
pullback and verifying the hypotheses for those groups are separate steps.
