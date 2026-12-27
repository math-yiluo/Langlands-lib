# Which changes of frame give the same class?

Consider the marked fibre in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §4.5.6 and Proposition 4.5.7, pp. 62–63. Write $Y$ for the curve
over the parameter field $\Omega$, $J$ for the smooth affine commutative
group obtained by specialization and $M$ for its fibre at the mark.
`Framing.frameEvaluation` evaluates a section over $T\times_\Omega Y$
at the marked point to give an element of $M(T)$. It commutes with restriction
in $T$ by naturality of the marked section and of the base change adjunction.

`Framing.FrameKernelQuotient` consists of a smooth affine group scheme $Q$
and an fppf surjective homomorphism $q:M\to Q$ such that on every test $T$
the kernel of $q$ equals the kernel of
[`unitClassHom`](FramedClassKernel.md). The latter sends $g$ to the class
of the trivial torsor with frame $g$. Thus the two maps identify precisely
the same pairs of frames, by taking their ratio.

`Framing.frameKernelQuotient_nonempty` constructs such data when $\Omega$
is algebraically closed, sections of $J$ inject naturally into a finite
étale group and marked evaluation is injective on every test. This is a
deduction for one fibre of the rigidification problem. It does not presume
that the framed functor is representable.

Take the [smooth affine quotient](FiniteFrameQuotient.md) by the constant
group attached to the [finite image](SectionBound.md) of evaluation over
$\Omega$. A point killed by $q$ factors through this constant group.
Locally it is the restriction of the evaluation of a rational section,
so its framed class is trivial. This equality descends by the
[sheaf property of framed classes](FramedDescent.md), using injectivity
at the mark. Conversely a trivial framed class gives an evaluation of a
section over $T\times_\Omega Y$. Local constancy of sections makes this
locally the evaluation of a rational section, hence locally killed by $q$.
The fppf sheaf property of $Q$ gives the result on $T$.
