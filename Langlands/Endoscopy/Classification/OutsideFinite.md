# Compact open tests at exceptional finite places

`OutsideFiniteStatement` is a local calculation for the fixed factors in the late comparison. Arthur, *The Endoscopic Classification of Representations*, Proposition 7.2.1(ii), pp. 396–397, allows a ramified quasicharacter among the indicated constituents away from the selected places. A spherical test at a prescribed maximal compact subgroup need not detect a ramified representation. The calculation applies as well to admissible smooth full inductions such as those considered in Arthur, p. 44, (1.5.1), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, p. 33.

For a compact open subgroup $K$ contained in `H.identity`, `levelTest` is $e_K=1_K/\operatorname{vol}(K)$ for the full Haar measure. It satisfies $e_K^* * e_K=e_K$. For any finite family of admissible smooth complex representations $V_j$ the value of the unsigned character sum on $e_K$ is
$$
\sum_j \dim V_j^K.
$$
If some $V_j$ is nonzero, inside any prescribed open subgroup there exists such a $K$ with nonzero sum. Repeated indices contribute separately. The assertion requires neither irreducibility nor unitarizability. In an application one still needs the actual models, a nonzero member and the identification of the shifted origin with the indicated sum up to a nonzero scalar. This calculation does not supply a transfer identity.
