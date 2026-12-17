# Transversality along the Kostant slice

`Langlands.Ngo.kostant_transverse` supplies the linear algebra for the orbit
map of the section in `RegularOrbitStatement`. Write $e$ and $f$ for
`principalPlus` and `principalMinus`, and $C$ for the kernel of $[e,-]$.
Given the principal grading theorem and `GoodCharacteristic`, for any
$k$-algebra $A$ and any $\xi \in f+C_A$, it proves

$$
\mathfrak g_A = [\mathfrak g_A,\xi]+C_A.
$$

Here $C_A$ denotes the $A$-span of the image of $C$. The conclusion gives a
sum decomposition of each vector, with no uniqueness assertion.

## From homogeneous vectors to the slice

Use the bounded graded $\mathfrak{sl}_2$ action in `PrincipalGradingStatement`.
The characteristic bound permits the splitting lemmas of
`Langlands.Algebra.GradedSl2SplittingProof`. In degree $n\geq 0$ they
write a vector as $[f,y]+z$, with $y$ in degree $n+1$ and $z\in C$.
In degree $n<0$, `map_raise_eq` for the reversed action supplies $y$ with
$z=0$.

The proof descends from the upper bound of the grading. Let $W$ be the
sum of the image of $[\xi,-]$ and $C_A$. To show that the image of
$[f,y]+z$ belongs to $W$, replace $f$ by $\xi$. The error term is a sum
of brackets of $y$ with vectors from $C$. The description `ker_raise_eq_iSup`
expresses the latter using degrees $j\geq 0$. Bracket compatibility under
scalar extension and `lie_mem_principalGrade` put each bracket in degree
$j+n+1>n$, where the induction hypothesis applies. The bounded grading
makes this descent well founded. The spanning property of the grading and
the surjectivity of `Lie.kernelScalarExtension` give the assertion for
arbitrary vectors over $A$. Skew symmetry puts the bracket in the order
used by the differential of the orbit map.
