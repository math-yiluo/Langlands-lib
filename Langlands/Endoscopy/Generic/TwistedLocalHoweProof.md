# Fourier extension and local bounds for the normalized descent

`twistedLocalHowe` proves `TwistedLocalHoweStatement` at the universe levels of the statement.

## The normalized descent

Apply `twistedPush` with translation and scalar equal to one. Since $\Theta$ kills the twisted differences, this gives
$$\Theta(P(u,b))=\Theta(P(v,b'))$$
for every $u$ of integral one whenever all conjugation-invariant distributions on $H$ agree on $b$ and $b'$. Taking $u=v$ and $b'$ a conjugate of $b$ shows that the descent $\Theta\circ P(v)$ is a conjugation-invariant distribution on $H$. Taking $b'=b$ shows that $\Theta(P(u,b))=\Theta(P(v,b))$ for every $u$ of integral one.

## Coefficients on one lattice

Apply `chartFourier` (the proof of `ChartFourierStatement`) to the descent $\Theta\circ P(v)$ and the chart $e$. It gives a distribution $Q$ on $Y$ with $\Theta(P(v,b))=Q(T\varphi)$ for all test pairs in the chart. Since $t_n^2\to0$, the dilates $R_n$ of $Q$ by $t_n^2$ are eventually invariant on each fixed test, and uniformly so on each translation level for compact sets of acting elements. The second property is `LatticeInvariance`, so the hypothesis of the statement gives `LocalHoweBounds N R`. With the first property and the finite cone, `LocalHowe.coefficients` gives a compact open subgroup $L$ of $Y$, an index $n$, and coefficients $a$, $c$ such that
$$R_n(f)=\sum_o a_o\,D.\mathrm{regular}_o(f)+\sum_j c_j\,D.\mathrm{lower}_j(f)$$
for all $L$-invariant tests $f$.

## Transport to a neighborhood of zero

Write $s=t_n^2$. By `isSelfDualBicharacter_pairingCharacter` the pairing character is self-dual; the annihilator $U$ of $L$ is an open subgroup, hence a neighborhood of zero, and its annihilator is $L$ by `compactOpenDoubleAnnihilator`. The neighborhood of zero for the germ is the chart source intersected with $sU$. For a test $\varphi$ supported there, `HoweGerm.onLattice` shows that the dilate of $T\varphi$ by $s$ is $L$-invariant, and this dilation cancels the one in $R_n$, so $R_n(\text{dilate of }T\varphi)=Q(T\varphi)$. Square homogeneity (`SquareHomogeneous`: an orbital term of dimension $d$ takes the value $\rho^d$ times its value at a test, on the dilate of that test by $t^2$, where $\rho$ is `dilationRadius t`) turns the right side of the expansion into the orbital terms evaluated at $T\varphi$, multiplied by powers of the dilation radius of $t_n$. The coefficients of the statement are therefore
$$a_o\,\rho^{D.\mathrm{dim}},\qquad c_j\,\rho^{D.\mathrm{lowerDim}_j},\qquad \rho=\texttt{dilationRadius}(t_n).$$
They do not depend on $u$.

Finally, for $u$ of integral one, `GermDilation.transport` gives a test $f$ on $H$ with `InChart e φ f`, and `chartTransport_eq` gives `tensorLift e P u φ` $=P(u,f)$. Hence $\Theta$ of the lift is $\Theta(P(u,f))$, which by the first section equals $\Theta(P(v,f))=Q(T\varphi)$, which proves `TwistedGerm` with the coefficients above.
