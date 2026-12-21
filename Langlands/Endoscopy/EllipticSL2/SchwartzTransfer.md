# Schwartz–Bruhat transfer from the regular semisimple set

Let $F$ be a proper nontrivially normed field of characteristic zero and
$T$ the norm-one torus for a nonsquare $d$. Use a continuous nonarchimedean
absolute value $v$ and assume `LocalClasses d`. Choose a nonnorm $u$, a
Whittaker parameter $t$, and a scalar $L$ for the lambda factor.

`regularSource F` is the subspace of [Schwartz–Bruhat functions](../../HarmonicAnalysis/Basic.md)
on $G=\mathrm{SL}_2(F)$ vanishing wherever $\operatorname{tr}(\delta)^2=4$.
Local constancy implies that the topological support misses this set.
The complex-linear map `regularSchwartzTransfer` sends this subspace to
Schwartz–Bruhat functions on $T$, with the [regular formula](RegularTransfer.md)
on regular elements and zero at singular elements. The transfer is locally
constant by [the discriminant support bound](TransferSupport.md) and has
compact support since $T$ is compact.

The intermediate map `regularTransferLinear` takes **all** Schwartz–Bruhat
functions on $G$ to functions on $T$ with this same convention. Properness
of the two regular orbit maps gives integrability for group measures finite
on compact sets. This justifies addition under the integral. The unrestricted
map makes no assertion of local constancy at singular points.

`exists_regularSchwartzTransfer` uses arbitrary Haar measures on $G$ and
$T$. One [compatible family](Haar.md) of quotient measures works for every
input in `regularSource F`. The output is invariant under inversion and
satisfies the ordinary transfer identity. The [comparison of transfer
equations](Transfer.md) gives the identity at every regular lift to the
root cover if $L^2=\kappa(-1)$. For the auxiliary equation one also assumes
`IsChi d χ` and cancellation of the root parameter by $\theta$ pulled
back along the Hilbert map. The lift assertions are equations of values.
The Schwartz–Bruhat conclusion concerns the ordinary torus.

This construction uses the elliptic formula in Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, pp. 58–59 and Example 3.37,
pp. 74–75, and the change of presentation in Kaletha, *Covers of reductive
groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.
