# The kernel of `J → J♭` on local Picard groups has dimension `δ`

The module `Langlands.Ngo.LinearSpringer.GLPicardKernelStatement` states
`GLPicardKernelStatement`, the case \(\mathfrak{gl}_n\) of the dimension formula
for local Picard groups in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), §3.8, Corollaire 3.8.3 (printed p. 49), with the
identification of §3.6 (printed p. 46) of the regular centralizer and its Néron
model as unit groups.

## Setting

Let \(K\) be an algebraically closed field and \(P\) a monic polynomial of
positive degree over \(\mathcal O=K[[t]]\) whose image over \(K((t))\) is
separable (`genericPolynomial P`). The module
`Langlands.Ngo.LinearSpringer.SpectralOrder` defines the spectral order
`B P` \(=\mathcal O[x]/(P)\), its normalization `normalization P`
\(=B^\flat\), the inclusion `orderToNormalization P hP` \(:B\to B^\flat\), and
Serre's invariant `delta P hP` \(=\delta\), the \(K\)-dimension of
\(B^\flat/B\).

For finite bases `b` of \(B\) and `b'` of \(B^\flat\) over \(\mathcal O\), the
group schemes `FiniteFreeAlgebraUnits.groupScheme b` and
`FiniteFreeAlgebraUnits.groupScheme b'` over \(\operatorname{Spec}\mathcal O\)
are \(J=R_{B/\mathcal O}\mathbb G_m\) and \(J^\flat=R_{B^\flat/\mathcal O}\mathbb
G_m\), and `FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP)` is the
homomorphism \(J\to J^\flat\) induced by \(B\to B^\flat\). In Ngô's notation,
for \(a\) the characteristic polynomial \(P\), \(J=J_a\) and \(J^\flat=J_a^\flat\).

The local Picard groups are modelled as follows. `grassmannian J` (module
`Langlands.GroupScheme.Loop.Grassmannian`) is the functor of isomorphism classes
of framed \(J\)-torsors on the disc over commutative \(K\)-algebras. In the
module `Langlands.GroupScheme.Loop.PicardKernel`, `PicardLaw J` is a
commutative group law on it, natural in the algebra and inducing the product of
loops on trivial torsors; `IsLoopMap f p` (module
`Langlands.GroupScheme.Loop.GenericComparison`) says that \(p\) maps the class
of a loop \(g\) of \(J\) to the class of the loop \(f\circ g\) of \(J^\flat\);
`KernelPresentation L p Q` presents the group scheme \(Q\) over \(K\) as the
kernel of \(p\) on all affine test algebras, compatibly with the group law
\(L\).

## Statement

For all such \(K,P,b,b'\), every `PicardLaw` \(L\) for \(J\) and every \(p\)
with `IsLoopMap` for \(J\to J^\flat\), there is a group scheme \(Q\) over
\(\operatorname{Spec}K\) which is commutative (`IsCommMonObj`), affine and
locally of finite type, presents the kernel of \(p\) (`KernelPresentation L p
Q`), and whose underlying space has Krull dimension \(\delta\)
(`topologicalKrullDim`).

The binders `[Smooth (FiniteFreeAlgebraUnits.groupScheme b).X.hom]` and
`[Smooth (FiniteFreeAlgebraUnits.groupScheme b').X.hom]` are needed to form the
torsor functors. They hold: `FiniteFreeAlgebraUnits.groupScheme_smooth` in
`Langlands.GroupScheme.FiniteFreeAlgebraUnits` proves both, and since
smoothness is a proposition the statement does not depend on the instances
chosen.

## Relation to the source

Ngô's Proposition 3.8.2 and Corollaire 3.8.3 compute the dimension of the local
Picard group as the length of \(\operatorname{Lie}J_a^\flat/\operatorname{Lie}J_a\);
for \(\mathfrak{gl}_n\) this is \(B^\flat/B\), of length \(\delta\). The
statement here is the kernel of \(J\to J^\flat\) in the form of
`Langlands.GroupScheme.Loop.PicardKernelStatement`, specialized to the unit group
schemes of \(B\) and \(B^\flat\). The module states the theorem and does not
prove it.
