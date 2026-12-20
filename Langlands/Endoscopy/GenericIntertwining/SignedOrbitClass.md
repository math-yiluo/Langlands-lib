# A quadratic action on root lines

The pinned determinant in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix
A.6, proof of Lemma A.6.1, pp. 155–156, involves fixed root lines and
pairs exchanged by the diagram involution. This linear algebra statement
computes their contribution in the exact Grothendieck group of continuous
complex representations.

Let $A$ be a finite-dimensional continuous representation of a topological
group $G$ and $\eta$ a continuous character satisfying $\eta^2=1$. Index a
basis $b$ by a finite set with involution $\sigma$. Elements of $\ker\eta$
act trivially. For $\eta(g)=-1$ suppose
$$
 A(g)b_j=c_j b_{\sigma j},\qquad c_j c_{\sigma j}=1.
$$
Choose a Boolean function $s$ marking one member of each exchanged pair.
At a fixed index $s(j)$ is true precisely for $c_j=-1$, with $c_j=1$
otherwise. These conditions are expressed by `SignedOrbit.Monomial`.

`SignedOrbitClassStatement` identifies the exact class of $A$ with the
sum over $j$ of the class of $\eta$ when $s(j)$ is true and of the trivial
line otherwise. In particular an exchanged pair contributes one of each.
The formula also allows the trivial character.
