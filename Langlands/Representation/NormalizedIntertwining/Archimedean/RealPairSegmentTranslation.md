# Translation for two conjugate pairs of blocks

`PairTranslation.realPairSegmentTranslation` specializes the central projection argument of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, pp. 631–633, to the four-block flag with sizes $r,s,s,r$ and grades $2,1,-1,-2$. Reversal of the full coordinate list pairs opposite grades. Write $a'=m$ when `both` holds and $a'=0$ otherwise. The exterior degree $p$ is respectively $r+s$ or $r$.

Suppose $0\le u\le t$ and $|b-b'|\le t-u$. The real parts of the four diagonal coefficients of the inducing line are assumed to be

$$
 b-t-m+s+\tfrac12,\quad b'-u-a'+\tfrac12,\quad
 b'+u+a'-s+\tfrac12,\quad b+t+m-r-s+\tfrac12.
$$

The parabolic and its projection have the indicated upper block and block diagonal matrix descriptions. Given cohomological inductions in the same degree from the line and from its extremal twist, the latter realizes the generalized central character summand in the tensor of the former with `realTranslationTensorPair`. The character is evaluated at the shifted diagonal list plus the extremal weight minus the ambient $\rho$. Existence of these inductions and irreducibility are separate issues.

The proof uses the first and last $p$ coordinates for the two exterior subsets. The grade strictly separates each from its complement in the required direction. Reading the blocks from last to first and reversing each block gives a bijection from the four strings to the coordinates, with no padding. `base` subtracts $\rho$ at the explicit block offsets $0,r,r+s,r+2s$ to get descending strings with heads $b+t+m,b'+u+a',b'-u-a',b-t-m$. `weight` counts the occurrences of each coordinate in the repeated exterior subsets. The corrections in string order are $-m,-a',a',m$, and their total negative magnitude is $mp=rm+sa'$. These computations verify `RealSegmentTranslationData`, so `realSegmentTensorProjection_extremal` gives the projection.
