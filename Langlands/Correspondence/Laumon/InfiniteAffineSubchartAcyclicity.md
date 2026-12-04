# Local acyclicity of the torsion kernel on the strict affine subchart

Write `X₁ = (A × D') ×_{D'} T_∞'` and `f₁ : X₁ ⟶ T_∞'` for
`infiniteAffineChartProjection k`. The sheaf `infiniteAffineTorsionKernel ψ` is the inverse
image of `infiniteFourierTorsionKernel k T ψ` on `X₁`. Here `T` is a finite commutative
coefficient ring with `#k` invertible and `ψ` is an additive character.

`isLocallyAcyclicAtRelative_infiniteAffineChart` proves local acyclicity of the
structure map of the strict chart of `X₁`, relative to the inverse image of the
underlying abelian sheaf of this kernel. It assumes universal torsion acyclicity
on `A × D'`, transport of local acyclicity by retracts and source open immersions,
and a unit value `ψ(c) − 1`. The proof compares the iterated base change to the
single base change along `S^nr ⟶ T_∞' ⟶ D'`. The comparison is an isomorphism,
so the source-open-immersion property transfers local acyclicity. Composition of
inverse images and the compatibility with forgetting the module structure identify
the sheaves on the iterated pullback.

`not_mem_range_fourierPlaneChartOpen` shows that the image in `A × D'` of a
geometric point of the strict special fibre misses the open `A × A'`. The image
projects to `∞'`, by the defining pullback equations. The geometric stalk
of extension by zero to `A × D'` at that point is zero. Inverse-image
compatibility for geometric stalks gives `isZero_sheafFiber_infiniteAffineTorsionKernel`.

The module also proves affineness of the strict total space, its special fibre,
and the geometric generic fibre, using pullbacks of affine schemes.

These results apply the universal local acyclicity of the torsion kernel in
Katz–Laumon 1985, Théorème (2.4.4), p. 376 of Publ. Math. IHÉS 62, to the chart of Laumon 1987,
Proposition (2.3.3.1)(i). The zero-stalk claim uses the same extension by zero
as in Laumon's proof on printed p. 161.
