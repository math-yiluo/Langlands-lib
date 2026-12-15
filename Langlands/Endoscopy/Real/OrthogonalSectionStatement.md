# Sections for the even orthogonal dual group

Write $H=\mathrm{SO}_{2m+2}(\mathbf C)$ in the split model of
`EvenOrthogonal`, $A=\mathbf Z^\times$ and $\alpha$ for `dualAction`.
The reflection $e$ in the last binary coordinate realizes $\alpha(-1)$
by conjugation. For a group $\Gamma$ and $\chi:\Gamma\to A$, let
$L_\chi=H\rtimes_{\alpha\circ\chi}\Gamma$. An `OrthogonalSection` is a
group homomorphism $\varphi:\Gamma\to L_\chi$ with second coordinate the
identity. Write $c_\varphi$ for its first coordinate. Its `toFull` is
$$
 \rho_\varphi(\gamma)=c_\varphi(\gamma)\,e^{(1-\chi(\gamma))/2}.
$$

`OrthogonalSectionStatement` asserts a bijection by this formula onto
`OrthogonalImage`, the orthogonal representations of determinant $\chi$
viewed over $\mathbf C$. It identifies the centralizer in $H$ of the
section with the special centralizer of the image, and identifies all
transporters. Specifically, the isometry corresponding to $(h,a)\in
H\rtimes A$ carries $\rho_\varphi$ to $\rho_\psi$ by conjugation if and
only if `Intertwines` holds, namely
$$
 h\,\alpha(a)(c_\varphi(\gamma))=
 c_\psi(\gamma)\,\alpha(\chi(\gamma))(h)\quad(\gamma\in\Gamma).
$$
Taking $\psi=\varphi$ computes the full centralizer. Existence of $h$ for
$a=-1$ in that case is `Stable`, equivalent to special conjugacy of the
image to its reflection. These comparisons come from multiplication in
$H\rtimes A$ and the unique factorization of a full isometry supplied by
`EvenOrthogonal.assemble_bijective`.

For $d\in\mathbf R^\times$ and $r^2=d$ in $\mathbf C$, `realDiscriminant`
pulls the action on $r$ back along `RealWeil.toGalois`. The conditional
lemma `OrthogonalSectionStatement.real_centralizer` takes the comparison
and `EvenParameterCentralizerStatement` as hypotheses. It rewrites
finiteness of the dual centralizer and transports stability, obtaining a
finite abelian full centralizer mapping onto $A$. This gives the group
needed in the stable case of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix E.1,
pp. 195–196. The comparison is algebraic. It imposes no continuity or
boundedness and makes no inference of finiteness from discreteness.
