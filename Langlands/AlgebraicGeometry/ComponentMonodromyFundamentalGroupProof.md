# Component stabilizer and inertia from monodromy

`Langlands.AlgebraicGeometry.componentMonodromyFundamentalGroup` proves
[`ComponentMonodromyFundamentalGroupStatement`](ComponentMonodromyFundamentalGroup.md).
Write \(C_U=C\times_X U\), let \(p\) be the chosen lift of \(u\) to \(C_U\),
and let \(D\) be the connected component of \(C\) containing its image \(x\).
Put \(I=\operatorname{componentInertia}(\rho,x)\) and
\(\alpha:\pi_1(U,u)\to\pi_1(X,ju)\). We compare the translates \(gp\)
with the orbit of \(p\) under the full group and under \(\ker\alpha\).
The argument uses the Library's geometry of finite étale covers and its
quotient theorem for finite locally free equivalence relations.

## The full orbit

The smooth connected curve \(X\) is integral (`integralBase`). Indeed, it
is locally Noetherian and reduced, and its stalks are domains, so it is
locally irreducible. The point \(u\) makes the open \(U\) nonempty, hence
irreducible. Finiteness over \(X\) makes \(C\) locally Noetherian. Normality
then gives irreducible, open and closed connected components of \(C\).

By `EtaleInertiaTest.orbit_iff`, \(gp\) is in the full orbit precisely
when it lies in the same component of \(C_U\) as \(p\). Projection to \(C\)
preserves this condition. It also reflects it by
`EtaleInertiaTest.mem_component_of_open`, since the intersection of a
component with the open \(C_U\) is irreducible whenever nonempty. Thus the
condition is \(gx\in D\), exactly membership in the component stabilizer
(`full_image`).

## A finite étale quotient of the marked component

To bound the kernel orbit, we construct a finite étale \(Y\to X\) and a map
\(b:D\to Y\) over \(X\) whose equal geometric images come from \(I\)-orbits.

The scheme \(D\) is integral (`component_integral`). Its finite map to \(X\)
is surjective (`component_surj`), since its closed image contains the
nonempty open image of \(V=D\times_X U\to X\). Here \(V\) is the clopen
subcover of \(C_U\) containing \(p\). A surjection of integral schemes
sends the generic point to the generic point, so `curveFlat` gives flatness
over the smooth curve by `Scheme.Hom.flat_of_apply_genericPoint_eq_genericPoint`.

In \(T=D\times_X D\) let \(S_g\) be the locus where the second projection
to \(C\) equals \(g\) applied to the first. It is closed by the closed
diagonal of \(C\to X\). The residue field calculation in `equalityLocus`
identifies membership for a field-valued point with equality as morphisms
to \(C\). The \(S_g\) cover the part of \(T\) over \(U\) by geometric
transitivity of the torsor. This part is dense because \(T\to X\) is open
by flatness and local finite presentation. Since \(\Gamma\) is finite, the
closed union of all \(S_g\) therefore covers \(T\).

Suppose \(S_g\) meets \(S_h\) with \(h\in I\). Lift a point of the
intersection to a geometric point. Its first coordinate is fixed by
\(h^{-1}g\), which therefore preserves \(D\) and belongs to the generating
set of \(I\). It follows that \(g\in I\) (`collision`). Consequently
\[
  R=\bigcup_{g\in I} S_g,\qquad
  T\setminus R=\bigcup_{g\notin I} S_g
\]
are both closed (`inertiaLocus`). Give \(R\) its open subscheme structure.

On geometric points the relation \(R\) is the orbit relation of \(I\).
Factoring a map through an open subscheme can be checked on geometric
points, so reflexivity, symmetry and transitivity give the corresponding
maps of schemes (`clopenQuotient`). Both projections \(R\to D\) are finite,
flat and locally of finite presentation, by base change and the clopen
inclusion. Each class lies in an affine open obtained by pulling back an
affine open of \(X\) along the finite map \(D\to X\).
`finiteLocallyFreeEquivalenceRelationQuotient` now gives a finite faithfully
flat \(b:D\to Y\) with kernel pair \(R\). By `descendInvariantMap` the map
to \(X\) factors through \(e:Y\to X\).

The diagonal of \(e\) pulls back along \(D\times_X D\to Y\times_X Y\)
to the open immersion \(R\hookrightarrow T\), so it is open by faithfully
flat quasi-compact descent (`openDiagonal`). Separatedness and local finite
type descend to \(e\), and `isFinite_of_surjective_precomp` gives finiteness.
The scheme \(Y\) is irreducible by surjectivity of \(b\) and reduced by
faithfully flat descent. Thus `curveFlat` applies again to the surjection
\(e\). Its flatness, open diagonal and local finite presentation give
étaleness (`finiteEtaleDesc`).

## The kernel orbit

Lift \(p\) to \(V\). For \(\sigma\in\ker\alpha\), the lift and its translate
by \(\sigma\) have equal images in \(Y\) by functoriality of the fundamental
group action on \(V\to D\to Y\) (`kernel_fix`). Their projections to \(C_U\)
are \(p\) and \(\sigma p\) by naturality. If \(\sigma p=gp\), the kernel
pair description gives \(h\in I\) with the same action as \(g\) on the
marked geometric point of \(C\). Applying `collision` gives \(g\in I\)
(`kernel_subset`).

For the reverse inclusion,
[`EtaleInertiaTest.inertia_subset_kernel`](EtaleInertiaTestKernel.md)
uses pointed finite étale covers \(E\to X\). Each geometric fixed point on
\(D\) lifts to the marked component of \(C\times_X E\), so every generator
of \(I\) preserves that component. The orbit criterion on the product over
\(U\) identifies the test with the image of the inverse image under
\(\alpha\) of the stabilizer of the marked point of \(E\). Compactness and
the stabilizer neighbourhood basis give one such test whose orbit on \(p\)
is exactly the kernel orbit. This proves the second equality.

The construction only needs the marked component to meet \(C_U\), which
follows from the lift. It uses geometric fixed points directly. The theorem
retains the stated density and algebraic closure hypotheses.
