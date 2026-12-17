# Reduction of the Weil index to the toral summand

`Langlands.Endoscopy.Tempered.TriangularWeilStatement` isolates the linear
algebra and Weil index calculation of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, p. 190. There the opposite unipotent radicals contribute a
sum of hyperbolic planes to the Lie algebra, leaving the index of the Lie
algebra of the minimal Levi.

Let $F$ be a nonarchimedean local field of characteristic zero. Let $\beta$
be a symmetric bilinear form with trivial left radical on a finite-dimensional
space $V$, and let $e:T\times U\times W\to V$ be a linear isomorphism.
Identify the summands with their images. Assume
$\beta(U,T+U)=0$ and $\beta(W,T+W)=0$. These encode the orthogonality
and isotropy of the upper and lower summands in the triangular decomposition.
The linear decomposition and those two vanishing hypotheses are inputs.

The restriction `Triangular.crossPair` to $U\times W$ is a perfect pairing,
and `Triangular.toralPart` on $T$ has trivial left radical. For every
nontrivial unitary additive character $\psi$ the Weil index of
$x\mapsto\psi(\beta(x,x)/2)$ on $V$ equals that of its restriction to $T$.
Both $V$ and $T$ carry their finite-dimensional module topologies.
The statement includes the case of zero-dimensional summands.
