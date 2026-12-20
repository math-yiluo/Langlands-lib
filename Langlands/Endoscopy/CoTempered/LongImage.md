# The long image under transitivity of normalized induction

In AGIKMS, Theorem 6.5.1, Step 3, the image of the long operator is the induction from the maximal Levi of the image inside that Levi. `Mixed.UpperSeries.Image.ofInner` implements this passage for either column of the diagram. It also gives the value of the inclusion needed to compare the two unnormalized integrals.

At each parameter $s$, `Inner` uses the parabolic of the intermediate series $I$ as outer parabolic $Q=LU$. The two refinements $S,T$ define direct induction to $G$ and inner induction to $L$. The data give an operator $J$ between the two inner inductions and an injective intertwiner $j$ from the twisted inducing representation of $I$ into the second inner induction. They require equality of the ranges of $J$ and $j$ **in the Levi model**. The direct source and target have equivariant coordinates, with the target acting on values by a linear map $b_s$.

`LongImage.quotient_exists` chooses the unique preimage of $Jv$ under $j$. Injectivity proves that this defines an intertwiner $q$ with $jq=J$. Equality of the ranges proves surjectivity. To induce $q$, `LongImage.onto` applies smooth induction surjectivity to the maps inflated to $Q$ and twisted by the positive half modulus. Smoothness follows from continuity of the Levi projection and openness of the kernel of the half modulus. Intersection with the compact open subgroup of the series gives a cofinal system of compact open subgroups. The argument uses a closed $Q$ in a Hausdorff group.

`Inner.quotient` expands the direct source by transitivity and applies the induced $q$. `Inner.inclusion` applies the induced $j$ and flattens by inverse transitivity. Injectivity follows pointwise before flattening. Their composite is `Inner.long`, the transport of `Refinement.induce J` to the direct coordinates. By the formula for a slice at the inner identity, the included section takes at $x$ the value
\[
  b_s\bigl((j(f(x)))(1)\bigr).
\]
The formula holds for all $x$ and in particular on the compact open subgroup. The construction requires second countability for transitivity, identification of the given long operator with `Inner.long` and independence of $v\mapsto b_s((jv)(1))$ from $s$. It leaves the specific classical refinements, inner image identification and comparison of long operators as inputs.
