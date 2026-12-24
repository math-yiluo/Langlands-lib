# Parahoric induction as a right adjoint

For profinite groups $G,L$ and `D : Pair ι` the functors on smooth complex
representations satisfy `D.res ⊣ D.ind` (`Pair.rightAdj`). This is the right
adjunction of Crisp–Meir–Onn, Theorem 2.15(2), in the ordered image model
of `Functors`. Compare Dat, §2.5 and Corollary 2.6, for restriction by
$e_Ue_V$ and its right adjoint. The proof here needs only the normalization
conditions of `Pair`, without a product decomposition. It works for smooth
representations of arbitrary dimension in the indicated universe.

Write $p_N:N\to R N$ for projection onto the image of $P Q=e_Ue_V$, with
its codomain restricted to that image. For an $L$-map $a:R N\to M$, the
corresponding $G$-map is given by `rightAdj_apply` as

$$n\longmapsto [g\longmapsto a(p_N(g n))].$$

To show that the functions belong to the inducing image, extend $a$ to an
$L$-map on $N$ and apply `standard` to the coefficient functions of that
extension. Naturality of averaging moves the two averages onto $N$
(`standard_natural`). Evaluation at one recovers $a$ on all values of
$p_N$, giving injectivity. Conversely, lift any map to the inducing image
through the surjection from the space of smooth equivariant functions.
Evaluate the lift at one on $R N$. The same averaging identity shows that
the resulting $a$ transposes to the given map. Both extension and lifting
use semisimplicity of smooth complex representations of compact totally
disconnected groups via the group algebra.

The formula commutes with precomposition by naturality of $p$ and with
postcomposition pointwise. In particular `rightCounit_apply` identifies the
counit on $p_{I M}(f)$ with $f(1)$.
