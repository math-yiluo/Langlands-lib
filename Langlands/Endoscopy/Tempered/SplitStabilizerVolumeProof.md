# Stabilizer measure from the regular centralizer exponential

`Langlands.Endoscopy.SplitBC.splitStabilizerVolume` proves `SplitStabilizerVolumeStatement`, the stabilizer term in the volume ratio for regular nilpotent orbit patches. This is a local calculation for the comparison of regular nilpotent coefficients in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).

## Scaling an additive measure

`Langlands.Endoscopy.SplitBC.StabilizerVolume.scaled` applies to a finite-dimensional space $V$ over a nonarchimedean local field $F$, an additive Haar measure $\mu$ and an open additive subgroup $U$ with $\mu(U)=1$. It gives, for every $t\in F^\times$,

$$
\mu(tU)=|t|_F^{\dim_F V}.
$$

The Lean equality takes the real measure in $\mathbb C$ and uses `dilationRadius` for the additive modulus $|t|_F$. Indeed, $tU$ is the preimage of $U$ under multiplication by $t^{-1}$. The determinant is $t^{-\dim_F V}$, and `map_linearEquiv_addHaar` uses its inverse modulus for the pushforward.
For any additive Haar measure $\mu_0$ used in a Fourier transform and compact open $U$, its volume $r=\mu_0(U)$ is finite and positive. Applying the formula to $r^{-1}\mu_0$ thus gives $\mu_0(tU)=r|t|_F^{\dim_F V}$.

## The stabilizer intersection

The stabilizer $H$ is the matrix centralizer of $Y$ in the group. It is closed, and its elements commute since each is a polynomial in the same cyclic matrix. Write $V$ for the Lie centralizer, $j$ for its inclusion into the Lie algebra and $L'=j^{-1}L$. This is a compact open additive subgroup since $j$ is a closed embedding. The centralizer exponential $E$ of `splitCentralizerExp` is an open embedding of the additive group of $V$ into $H$ by `OrbitScaling.exp_open`.

Normalize Haar measure on $H$ by giving $E(L')$ volume one. It is right invariant by commutativity. Its pullback along $E$ is an additive Haar measure giving $L'$ volume one. The scaling formula therefore gives volume $|t|_F^{\dim_F V}$ to $E(tL')$. The odd powers basis of `splitCentralizer` gives $\dim_F V=n$.

On $j^{-1}(\operatorname{source}(e))$, the map $E$ agrees with $e\circ j$ in the group. Indeed the exponential series terminates by nilpotence. The image of this open set under $E$ contains a neighborhood of the identity in $H$. Choose an ambient open neighborhood cutting out that image in $H$. By compactness of $L$, eventually $t_j L$ is in the chart source and maps into the ambient neighborhood. Thus any element of $H\cap e(t_jL)$ comes from a vector in the Lie centralizer whose image under $j$ is in the chart source. Injectivity of the chart there identifies its image under $j$ with the given lattice vector. Conversely $E(t_j L')$ lies in this intersection. This equality of sets gives the stated volume for one fixed measure along every contracting sequence.
