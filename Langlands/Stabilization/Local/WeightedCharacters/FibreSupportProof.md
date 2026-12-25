# Pullback of the compact height slice

`fibreSupport` proves `FibreSupportStatement`, following the geometric
argument in Mœglin–Waldspurger X.4.2, pp. 1184–1185.

A nonzero coefficient gives $V_g=V_m+V_l$ by the join condition. The
nonvanishing criterion `measureFactor_ne_zero_iff` gives disjointness of
$V_m$ and $V_l$. The linear part of `fibreHeight` is the restriction of
$P_l$ to $V_m$, with kernel $V_m\cap V_l$. Its trivial kernel gives a closed
embedding by finite dimensionality. Translation by $P_l X$ preserves this
property, proving `fibreHeight_embedding`.

The inclusions in $V_g$ give $P_gP_l=P_g$ and $P_g z=0$ for $z\in V_m$.
Thus the image has constant ambient height. The composite with the given
closed embedding of the fibre parameters is proper, so the preimage of the
compact slice is compact. It contains the support of the coefficient.

A continuous compactly supported function is integrable for every locally
finite Borel measure. For discrete parameters, the compact set contains
only finitely many points. In `count_support` the norm is therefore summable,
which gives integrability for counting measure. Restrict the integral to the
finite support and apply `setIntegral_finset`, with mass one at every point.
