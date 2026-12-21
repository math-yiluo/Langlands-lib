# Proof of the archimedean comparison for a classical path

The theorem `archimedeanClassical` supplies the refinement needed by
`archimedeanScalar` using `classicalPinned`. The following identifications
are in the exact group of continuous Weil representations.

For a trivial line the eigenbasis formula `SignedOrbit.class_of_eigenbasis`
with a singleton basis gives the class of the trivial character. For the
real Weil representation induced from the trivial complex character,
`ArchimedeanClassical.induced_trivial` uses the basis $(1,1),(1,-1)$.
Indeed $(x,y)$ has coefficients $(x+y)/2,(x-y)/2$. The even component
acts trivially, and the odd component swaps coordinates. The two
eigencharacters are therefore $1$ and the component character $η$. If
$p$ denotes this induced class then $p=[1]+[η]$. In particular the
unitary class $[1]+2(p-[1])$ is exactly $[1]+2[η]$.

`Parameter.action` takes the split centre inclusion and the absolute
returning coroots. The weight realization identifies their sum with $x$,
their image with the returning weights, and each fibre sum with $c_β$.
The full-fibre equality makes the prescribed Levi action apply to the
filtered set in `ArchimedeanLift.Action`.

Apply `classicalPinned` to the signed root bases. Its rows give the pinned
weight classes. In the complex case the diagram action fixes every root,
so the exchanged alternative in `classicalOrbitFibre` is impossible. Each
returning label belongs to the first positive system and its column is
the trivial class. In the real case the character $η$ has square one by
its parity formula. The line and induced-class computations identify the
three columns with the three rank-one classes. In addition the shape is
unchanged on replacing a returning root by its negative, hence so is its
real rank-one type.

These rows and columns give `Action.Refines` in both cases. The complex
and real parts of `archimedeanScalar` now supply the presentations and the
simultaneous identities at all allowed scales. The torus evaluation there
uses the inclusion of $x$ by construction.
