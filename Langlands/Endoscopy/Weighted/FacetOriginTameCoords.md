# Corrected Galois action on Lie coordinates at the origin

`OriginCoords.IntertwinesAdjoint S t v τ Φ` expresses compatibility between the semilinear coordinate action `TransportGeneration.sAct t v τ` and a homomorphism `Φ` on geometric points of the special fibre. If the adjoint action of a point carries the expansion of $z$ to the expansion of $z'$, then the adjoint action of its image under $Φ$ carries the expansion of the transformed $z$ to that of the transformed $z'$.

`Chart.OriginModel.adjoint_reduce_conj_tame` uses this condition to compare two integral sections $x,y$. Assume the chart realizes the transport, $v$ satisfies its position condition, $h$ shifts $v$ to the origin, and $σ$ realizes $τ$. Write $H$ for the group point of $h$ and $a=Hσ(H)^{-1}$. If the generic point of $y$ is $aσ(x)a^{-1}$, then the reduction of $y$ and the image under $Φ$ of the reduction of $x$ have equal adjoint actions.

## Coordinate calculation

The argument extends the shift calculation of `FacetOriginFrobeniusCoords` to the root-of-unity factors of an arbitrary tame operator. Write $P_d$ for the chosen rational power of the uniformizer at a depth $d$ of denominator prime to the residue characteristic. In `reduces_power_ratio`, $P_d/σ(P_d)$ is the Galois root ratio to the power $-\operatorname{num}(d)$. The ratio is a unit since its denominator-th power is one. Reduction on the fixed-field integers, the realization of $τ$, and `multiplier_of_mul_eq` give residue $τ.\mathrm{multiplier}(-d)$.

Suppose the source and target root values are $d,e$ and the chart multiplier $c$ has degree $s$, so that $e+s=d$. For a root coordinate $x$ reducing to $z$, `reduces_tame_root` uses the factorization

$$P_e σ(x/P_d)c=(c/P_s)(P_d/σ(P_d))σ(x).$$

The three factors give the graded residue of $c$, the negative-depth multiplier and the residue Galois action on $z$. In `reduces_tame` we first undo the shift, translate by $σ$, then shift again. The chart's root permutation and this factorization give the root coordinates of `sAct`. The toral coordinates follow by the action on characters and `reduces_galois`.

## Adjoint comparison

`sAct_surjective` inverts the permutation, nonzero scalars and residue field automorphism explicitly. Thus each test vector in the special Lie algebra is the expansion of a transformed tuple. Lift the original tuple to the lattice at the origin. The adjoint action of the generic point of $x$ preserves that lattice by the integral point criterion. Apply `reduces_tame` to the lift and its adjoint image. Naturality of the generic adjoint action and conjugation by $a$ identify the resulting pair as input and output for $y$. The two applications of `OriginModel.adjoint`, together with `IntertwinesAdjoint`, give equality on the test vector.
