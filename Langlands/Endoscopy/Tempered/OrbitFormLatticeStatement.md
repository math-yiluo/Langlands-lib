# A self-dual subgroup modulo the centralizer

`Langlands.Endoscopy.Tempered.OrbitFormLatticeStatement` supplies the
lattice used to normalize regular nilpotent orbital integrals in the
coefficient comparison of AGIKMS, Appendix D.4, p. 189. This is an
auxiliary linear algebra result over a nonarchimedean local field.

Let $Y$ be finite dimensional with its module topology, $\psi$ a
nontrivial continuous unitary additive character and $\beta$ a
nondegenerate symmetric bilinear form. If the endomorphism $d$ makes
$(z,y)\mapsto\beta(z,dy)$ alternating, there exists a compact open
additive subgroup $M$ of $Y$ satisfying

$$
\{y: \psi(\beta(z,dy))=1\text{ for every }z\in M\}= M+\ker d.
$$

For $d=\operatorname{ad}(x)$ and an invariant pairing, the kernel is
the Lie centralizer of $x$. The equality gives the annihilator condition
in the matrix slice calculation. No stability of $M$ under a chosen
projection or under the ring of integers is asserted.
