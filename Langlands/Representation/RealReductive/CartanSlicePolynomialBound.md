# Polynomial bounds from tests on a Cartan slice

Fix a θ-stable Cartan and a sorted weight basis $B$ for the slice. `HasCartanSliceTestBound` is a local test property of a complex function $\Theta$ with real majorant $\varphi$. Write $a_i(g)$ for the adjoint eigenvalues indexed by negative letters. Fix $\delta>0$ and a neighborhood $W$ of zero in the Cartan. On elements fixing the Cartan pointwise with
$$
 \delta(1+|a_i(g)|)\le |1-a_i(g)|
$$
for every index, suppose all $g\exp y$ for $y\in W$ are regular. For $|c|\le 1$, any common lower bound for $\operatorname{Re}(c\Theta(g\exp y))$ must be at most $C\varphi(g)$, with $C\ge0$ depending only on the chosen neighborhood and separation for these fixed data.

`polynomialBound_of_cartanSlice_test` assumes the norm-one group is the whole group, the slice test holds, and $\sqrt{|D|}\varphi$ has a polynomial bound in one plus Cartan length. Put $P(g)=\prod_i(1-a_i(g))$. Suppose for each regular $g$ fixing the Cartan pointwise the function
$$
 y\longmapsto e^{\rho(y)}P(g\exp y)\Theta(g\exp y)
$$
agrees along regular segments from zero with a member of one fixed finite-dimensional complex space of real analytic functions. Here $\rho$ is a fixed complex-valued real-linear form. The conclusion is a polynomial bound for $\sqrt{|D(g)|}|\Theta(g)|$ on this regular set.

For the proof, a failure of a bound at the degree of the given majorant supplies a sequence $g_n$ violating the bound with constants $n$. In particular the weighted values are positive, and each analytic numerator is nonzero by evaluation at zero and the slice regularity criterion. Use an ultrafilter refining the filter at infinity. The root character formula and `cartanSliceAdjointEigenvalue_mul_cartanSlice` put the segment condition in the form required by `exists_cartan_shift_bound`. It gives a fixed shift $x$ and $\varepsilon>0$. Eventually $h_n=g_n\exp x$ satisfies the separation condition, and the shifted lower bound on a fixed neighborhood of $x$ transfers to a neighborhood of zero by `cartanSlice_add`. The test property gives
$$
 \varepsilon |P(g_n)| |\Theta(g_n)|\le |P(h_n)|\varphi(h_n) C.
$$
By `norm_sliceProduct`, $|P(g)|=\sqrt{|D(g)|}\sqrt{\prod_i |a_i(g)|}$. The square root of the product of moduli at $h_n$ is the corresponding positive factor at $g_n$ times $\sqrt{\prod_i|e^{\alpha_i(x)}|}$, independent of $n$ after cancellation. Hence the original weighted values are bounded by a fixed nonnegative multiple of $\sqrt{|D(h_n)|}\varphi(h_n)$. Applying `exists_one_add_cartanLength_le_mul` to $h_n$ and $\exp(x)^{-1}$ bounds one plus its length by a constant times one plus the length of $g_n$. This contradicts the choice of sequence.
