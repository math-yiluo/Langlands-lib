# Local orbital transfer near a split pair with equal powers

`KPRankTwoSplitTransferStatement` specializes [local matching](KPRankTwoAffineTransfer.md) to pairs $p=(a,d)$ such that $d$ is a nonzero square and $B_n(p)=0$. For every covering Schwartz–Bruhat test there must be a linear Schwartz–Bruhat test matching it on a neighborhood of $p$, with the even-degree hypotheses and normalization of `KPRankTwoTransferOn` and with $a^2-d\ne0$. The equation is imposed for regular powers in this neighborhood.

This is an internal local problem arising from `KPRankTwoOrbitalTransferStatement`. Writing $d=b^2$, the two distinct eigenvalues $a\pm b$ have powers differing by $2bB_n(p)$. Thus the power at the center is scalar. The split constant term calculation of `KPSplitHeckeIntegralDescent` motivates looking for an extension of the normalized orbital integral in the two diagonal variables as their powers coalesce. This module states the local transfer.
