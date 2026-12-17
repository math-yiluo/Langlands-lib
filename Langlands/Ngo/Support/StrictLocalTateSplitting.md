# The abelian Tate summand over a strictly henselian base

`StrictLocalTateSplittingStatement` is the specialization argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5, printed p. 130,
with the fibre identifications of §7.1.4, pp. 111–112, made explicit.

Let $X$ be a strictly henselian local spectrum with Noetherian underlying
space, $t$ its closed point and $s$ any point. Fix a prime $\ell$. There is
a specialization by sections from the geometric coefficient fibre at $t$
to the one at $s$, natural in the coefficient module, with the following
property.

Take a smooth commutative group over $X$ of relative dimension $d$ with
geometrically connected fibres. Assume that $\ell$ is nonzero in both
residue fields. Let $G$ and $H$ denote the geometric fibres at $t$ and $s$,
respectively. Choose Chevalley quotients at both points. Write
$q:T(G)\to T(A)$ and $r:T(H)\to T(D)$ for their maps on rational Tate
spaces over $\overline{\mathbf Q}_\ell$.

Assume that $T(G)$ and $T(H)$ have been identified with the fibres of a
single coefficient module carrying an alternating pairing. Its two fibre
forms must have radical equal, under these identifications, to the image
of the Tate space of the corresponding affine kernel. Transport the
specialization to $\sigma:T(G)\to T(H)$, and the residue field Galois
action at $s$ to $T(H)$.

`HasFixedSplitTateImage` asserts that $q$ admits a linear section and that
there is a unique representation on $T(D)$ making $r$ equivariant. For
every linear section $\beta$ of $q$, the composite $r\sigma\beta$ is
injective, its image is fixed pointwise, and it has a Galois-stable
complement in $T(D)$. All these conclusions use the action induced by
transport of geometric germs. The hypotheses specify the fibre
identifications. Constructing those identifications for a particular
relative Tate sheaf is a separate comparison problem.
