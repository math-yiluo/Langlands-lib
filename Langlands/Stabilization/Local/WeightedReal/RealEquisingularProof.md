# Separation by regular orbital tests on an invariant neighborhood

`realEquisingularSeparation` proves `RealEquisingularSeparationStatement` of
`Langlands.Stabilization.Local.WeightedReal.RealEquisingular`. This is the
invariant neighborhood comparison for Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1 (2016), V.1.3, p. 475, and V.1.11,
pp. 489–490. The notation follows `RealEquisingular`. \(A\) is
`realArchOrbital`. \(Q\) is the quotient of the compact tests
\(C_c^\infty(\tilde M(\mathbb R))\) by the common kernel `realSourceKernel` of
the regular orbital integrals \(I(p,\omega,\cdot)\) (`realSourceForm`). The
projection is \(\operatorname{proj}\) (`ArchOrbital.proj`). For a semisimple
\(s\), \(F_s\) is the fibre `realClassFibre β s`: the elements \(ut\) with
\(t\) semisimple in the class of \(s\), \(u\) unipotent and \(u^{-1}t\beta(u)=t\).

The statement has three parts:

1. For every semisimple class, local agreement near \(F_s\) gives equal
   pairings with `realGeomAt` at \(s\).
2. The equisingular span `realEquisingularGeom` lies in `realGeom`.
3. Local agreement near every equisingular fibre gives equal pairings with the
   whole equisingular span.

## Invariant multipliers

`realSourceForm_multiplier` treats a compact test \(g\) with \(g=m\,f\)
pointwise, where \(m\) is invariant under twisted conjugation
(\(m(x^{-1}p\beta(x))=m(p)\)). For every regular index \(p\) it gives
\[
  I(p,\omega,g)=m(p)\,I(p,\omega,f).
\]
The orbital integral is the integral over the left quotient by the full
twisted centralizer of \(p\) of \(\omega(x)\,f(x^{-1}p\beta(x))\). Invariance
turns \(m(x^{-1}p\beta(x))\) into the constant \(m(p)\), which comes out of
the integral by `integral_const_mul`. If \(\omega\) is nontrivial on the
centralizer, `weightedOrbit` sets both integrands to zero. No integrability
is used.

## One semisimple fibre

`realGermAgreement.eq_on_geomAt` proves part 1. The hypothesis
`realGermAgreement` supplies a smooth function \(q\) on \(\tilde M(\mathbb R)\)
that is invariant under twisted conjugation and vanishes on \(F_s\). It also
gives a neighborhood of \(0\in\mathbb R\) with the following property: for
every regular \(p\) with \(q(p)\) in that neighborhood, the evaluations of
\(f\) and \(g\) at \(p\) agree. Choose \(r>0\) whose ball lies in this
neighborhood. Let \(b\) be the smooth bump function on \(\mathbb R\)
(`ContDiffBump`) equal to \(1\) on the closed ball of radius \(r/2\) and
\(0\) outside the open ball of radius \(r\). Put \(m=b\circ q\). Then \(m\)
is smooth and invariant under twisted conjugation.

Take a compact test \(u\) with \(\operatorname{proj}(u)=f-g\) and form the
compact test \(w=m\,u\). By the multiplier formula,
\(I(p,\omega,w)=m(p)\,I(p,\omega,u)\) for every regular \(p\), and this
vanishes. If \(|q(p)|<r\), then \(I(p,\omega,u)\) is the difference of the
evaluations of \(f\) and \(g\) at \(p\), which is \(0\) by agreement.
Otherwise \(m(p)=0\). Hence \(w\) lies in `realSourceKernel`, that is,
\(\operatorname{proj}(w)=0\).

Next, \(u-w=(1-m)\,u\) vanishes near every point of \(F_s\). For
\(x\in F_s\), \(q(x)=0\), and continuity of \(q\) gives a neighborhood of
\(x\) on which \(|q|<r/2\). There \(m=1\). So \(x\) is outside the
topological support of \(u-w\), and \(u-w\) belongs to
`ArchOrbital.away` \(F_s\). A distribution \(\delta\) in `realGeomAt` at
\(s\) lies in `ArchOrbital.supported` \(F_s\), hence
\(\delta(\operatorname{proj}(u-w))=0\). Therefore
\[
  \delta(f)-\delta(g)=\delta(\operatorname{proj} u)
  =\delta(\operatorname{proj}(u-w))+\delta(\operatorname{proj} w)=0 .
\]
Only the support condition on \(\delta\) and its linearity are used, not its
continuity or its finite orbit support.

## The equisingular span

`realEquisingularGeom` is the supremum, over the semisimple \(s\) satisfying
`realEquisingular`, of the submodules `realGeomAt` at \(s\). Each of these is
`ArchOrbital.geomAt`, the intersection of `realGeom` with the
\(F_s\)-supported distributions. So each lies in `realGeom`, which is part 2
(`iSup_le` with `inf_le_left`).

For part 3, assume `realGermAgreement` at every equisingular \(s\); the
function \(q\) and the neighborhood may depend on \(s\). Consider the linear
map \(\delta\mapsto\delta(f-g)\) on the continuous dual of \(Q\). By part 1,
each summand `realGeomAt` at an equisingular \(s\) lies in its kernel. A
supremum of submodules contained in a submodule is contained in it, so the
whole span lies in the kernel. Thus \(\delta(f)=\delta(g)\) for every
\(\delta\) in `realEquisingularGeom`, including finite sums of distributions
attached to different classes.
