# Ordinary character values on matched classes

`LocalLieFamily.ChartValues` requires a weight on rational classes to have
a specified evaluation function \(\chi\) on the cocharacter lattice in
every ordinary chart at a given toral point. This is the evaluation condition
in `RootInduction.IsCharacter` at one choice of the toral representative.

`ClassMatch.weight_eq` compares classes matched over two regular toral
representatives \(X,Y\) of the respective parameters. Assume the compatible
square roots and action of `RootComparison`, and assume both weights satisfy
`ChartValues` with the same \(\chi\). Then the weights agree at the matched
classes.

By `LocalLieFamily.origins` the two distinguished representatives \(x,y\)
admit simultaneous diagonalization after translating \(y\) by a rational
point \(n\). Use the resulting diagonalizer to choose the first ordinary
chart and use `OrdinaryChart.shift` for the second. Write \(j,s\) for their
centralizer embeddings, so \(\operatorname{Int}(n)\circ s=j\).

Let \(g\) represent the first rational class. `JointDiagonalization.translate`
shows that \(g\) carries \(n\cdot y\) to a rational point \(z\), jointly
diagonalized with the endpoint of \(g\) at \(x\). By uniqueness of this
partner and the matching condition, \(z\) is rationally conjugate to the
chosen representative of the second class. Hence \(f=g n_K\) represents
that class by `rationalClass_eq_iff`.

The positive cocycle of \(f\) in the Levi is
\[
 f^{-1}\sigma(f)=n_K^{-1}g^{-1}\sigma(g)n_K.
\]
After composing with \(j\), the two torus cocycles agree by the relation
between the embeddings. The monomorphism \(j\) cancels, giving equality
already in the torus, hence equality in cohomology by `classInvariant_repr`.
The shifted chart retained the duality map and cocharacter coordinates.
Thus the same fixed dual point evaluates both weights by uniqueness in
`OrdinaryChart.Evaluates`, and `classWeight_eq` gives the conclusion.
