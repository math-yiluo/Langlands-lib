# Integral bounds for the point of a Harris tuple frame

For a geometric matrix chart and a Frobenius extension, `MatrixBounds`
requires the matrices of a local point $\delta$ and those of $p\delta^{-1}$
to have integral entries at every embedding. `TupleFrame.matrixBounds`
proves these two conditions for a tuple frame over the test extension
when the underlying chart level agrees with the hyperspecial stabilizer.

Write $\Lambda$ for the extended reference lattice and
$\Phi(x)=\sigma(x)\delta^{-1}$ for the operator of the frame. The argument
uses the defining integrality test on the dual Dieudonné module. If
$\Phi(x)$ is integral, evaluation on Frobenius images shows that $x$ is
integral, since Witt Frobenius reflects integrality. Conversely evaluation
on Verschiebung images and $FV=p$ give $p\Phi(x)\in\Lambda$ whenever
$x\in\Lambda$.

For $x\in\Lambda$ take $y=\sigma^{-1}(x\delta)$. The first implication
gives $y\in\Lambda$, hence $x\delta\in\Lambda$ by stability under coefficient
Frobenius. The latter acts surjectively on the lattice since it has finite
order. Applying the second implication to a preimage therefore gives
$x(p\delta^{-1})\in\Lambda$. The identification `periodRightOrder_eq`
translates these two right multiplier conditions into the matrix bounds.
