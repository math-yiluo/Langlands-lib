# The geometric disc in a given coordinate

`Langlands.Ngo.Counting.CompletedDiscStatement` takes a nonarchimedean local
field $F$, a finite field $k$ with algebraic closure $K$, and a ring
isomorphism $d$ from the integers of $F$ to $k[[t]]$. Let $L$ be the
normed completion of the maximal unramified extension.

There is a ring isomorphism $e$ from $K[[t]]$ to the integers of $L$.
On spectra the map induced by its inverse, followed by the projection to
the base integer scheme, is the composite of coefficient extension and
the map induced by $d$. Under the inclusion into $L$, arithmetic Frobenius
acts on $e(x)$ by raising each coefficient of $x$ to the power $\# k$.

This is an internal comparison for the geometric disc in Ngô §8.5.8.
`UnramifiedLaurentDiscStatement` uses a Laurent series field with its standard
coordinate and the adic completion. Here the input matches the chosen
coordinate of an `OrdinaryPair`, and the output concerns the integer ring
used in the completed Lie cosets. The Frobenius convention is arithmetic.
