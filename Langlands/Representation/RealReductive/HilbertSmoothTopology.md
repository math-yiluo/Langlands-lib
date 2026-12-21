# Hilbert smooth vectors and the closed graph of word derivatives

`HilbertSmooth R π` carries the smooth vectors of the Hilbert representation $π$ of the real reductive group $G$ with the topology defined by all Hilbert norms of iterated Lie derivatives. This is the smooth-vector topology used here to compare Hilbert realizations with the smooth induction in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, §1.3, printed pp. 17–18 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`). The construction works for general Hilbert representations, including nonunitary ones.

`toSmooth` is the linear equivalence to `smoothVectorsFrechet R π.toFrechet`. The coordinate of $v$ at $[X_1,\ldots,X_n]$ is $dπ(X_1)\cdots dπ(X_n)v$. The empty coordinate is $v$ itself. `continuous_iff` tests continuity of families with values in this space by continuity in each Hilbert coordinate. `operator` is continuous because applying $dπ(X)$ to the vector appends $X$ to the coordinate index.

`isClosedEmbedding_coordinates` realizes the space as a closed linear subspace of the product of Hilbert spaces over all finite words. The range consists precisely of families $f$ for which $f(X::w)$ is the derivative of $f(w)$ along $X$. Indeed, induction identifies every entry with the corresponding word applied to the empty entry. By the fundamental theorem of calculus the condition on each pair $x=f(w)$ and $y=f(X::w)$ is equivalent to

$$\pi(\exp(tX))x-x=\int_0^t \pi(\exp(sX))y\,ds$$

for all real $t$. Each equation is closed by joint continuity of the action and continuity of integration on a fixed compact interval.
