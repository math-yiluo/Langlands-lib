# Norms of indivisible restricted roots

Use the diagram lattices of `DiagramAmbientRegular`. The root test is
that of Waldspurger, *Endoscopie tordue*, manuscript pp. 27 and 36.
The cases of the explicit factor are those of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.2.2, pp. 32–33.

Write $g$ for the inclusion of the fixed lattice and $\pi$ for the
quotient map. `diagramRestriction` is $\alpha_{\rm res}=\alpha\circ g$.
If $\chi$ is the character of the quotient with pullback the sum of
the orbit of $\alpha$, then

$$
 \chi(\pi(g(y)))=d_\alpha\alpha_{\rm res}(y),
 \qquad d_\alpha=|\langle\theta\rangle\alpha|.
$$

Here evaluation is the integral pairing. `IsDiagramNorm.on_fixed`
proves the formula by summing identical evaluations. The image of
$\pi g$ contains $n$ times the quotient lattice, since the norm of
length $n$ of any lift is fixed and projects to $n$ times the original
element. Thus the formula determines $\chi$ by the perfect pairing.
`IsDiagramNorm.eq_iff` compares two such characters. The period is
positive, so `IsDiagramNorm.fixed_iff` identifies the stabilizer of
$\chi$ with that of $\alpha_{\rm res}$ for transformations compatible
with the displayed pairing.

`DiagramRootOrbit` records a representative $\alpha$ with indivisible
restriction, its norm character and the orbit length condition
$d_\alpha=2d_\beta$ whenever $\beta_{\rm res}=2\alpha_{\rm res}$.
The length condition is a hypothesis on the representative. It implies
that the two norm characters agree by the displayed formula.
`Multipliable` means that such a double exists. The value `dualNorm`
evaluates the sum of the translates of the coroot over the orbit length
at the endoscopic element $s$. It and `Multipliable` determine `kind` by
the four cases of I.2.2.

Assume norm characters exist for all ambient roots. Ambient regularity
at $\gamma$ excludes $\chi(\gamma)=1$ by indivisibility. In the
multipliable case it also excludes $\chi(\gamma)=-1$ by applying the
type three test to the double. `regular` deduces the nonvanishing
conditions for the explicit factor in any field mapping into the
coefficient field with the specified evaluation.

`active_iff` reads off from the four cases which factors have a linear
term at the finite part. Writing $u$ for `dualNorm`, they all require
$u\ne1$. The positive sign requires $u\ne-1$ in the multipliable case,
and the negative sign requires multiplicability. Under
`HasDiagramCentralizerRoots`, `active_root` shows that the corresponding
root of the connected centralizer is the restriction for the positive
sign and its double for the negative sign. This is an inclusion. The
indexing of all factors by Galois orbits is a separate issue.
