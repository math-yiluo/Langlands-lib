# Localizing the coefficient map

The coefficient map of J. Arthur, *A stable trace formula I. General
expansions*, §1, pp. 15–16, is used both over the global field and over
its completions. Here is the comparison for any field extension $K/k$.
Let $G/k$ and $H/K$ be connected reductive group schemes, and let
$e:G_K\simeq H$ be a specified isomorphism. If $g\in G(k)$, write $g'$ for
the image under `rationalExtend` followed by `rationalPoints.map e.hom`.
Then `weylPolynomial_localize` gives
\[
 P_{H,g'}=P_{G,g}\mathbin{.}\mathrm{map}(k\to K),\qquad
 P_{G,g}(X)=\det((1+X)I-\operatorname{Ad}(g)).
\]
In particular, `weylDiscriminant_localize` identifies the discriminant of
$g'$ with the image of that of $g$. The comparison allows any local model
identified with the base change by $e$.

`localizedLieEquiv` takes the tensor product of the Lie algebra with $K$
to the dual-number kernel at $K$, identifies this with the kernel for
the pullback group, and applies the differential of $e$. On points,
projection from the pullback takes the extended section to the original
section composed with the base morphism. Naturality of conjugation for
coefficient maps and group homomorphisms therefore makes this linear
equivalence intertwine the adjoint actions on pure tensors. Subtracting the
identity and using tensor product induction gives conjugate shifted
endomorphisms. Invariance of characteristic polynomials under conjugation
and their compatibility with scalar extension give the formula above.
Since the field map is injective, the first nonzero coefficient has the
same index after extension, which proves the discriminant formula.
