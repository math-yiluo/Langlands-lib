# Integral powers and divided powers

Let $V_n$ be abelian groups and $W_n$ complex vector spaces. Fix maps
$D_j$ on the first family and $T_j$ on the second, each linear over its
respective ring and going from rank $d+j+d$ to rank $j$.
`GradedDerivative.power D k m n` composes $k$ maps from rank $n$ to rank
$m$, giving zero unless $n=m+2dk$. At order zero it is the identity on
the matching rank. `power_succ` removes the first map from the source
side, also when the ranks disagree.

`power_relation` compares this integral power to $k!$ times the
corresponding component `toRank` of the divided power on the complex
direct sum. Any family of relations between the two spaces containing
$(0,0)$ and preserved by simultaneous application of $D_j,T_j$ holds
for these outputs if it holds for the inputs. Induct on $k$ in the
matching rank. The extra factor $k+1$ in the next factorial cancels
the inverse in `toRank_succ`. For unequal ranks both outputs vanish.

This is an algebraic consequence of the normalization of the iterated
derivative in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3,
Appendix C.2. Keeping the factorial on the complex side permits relations
that only encode integral multiplicities on the ordinary side.
