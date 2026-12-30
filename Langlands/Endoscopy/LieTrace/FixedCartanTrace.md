# Truncated trace on fixed Cartan quotients

This is the fixed-quotient form of [the unfolded Lie algebra Weyl expansion](UnfoldedWeyl.md). It expresses the compact truncation in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, p. 63, in terms of the same Cartan integrals that occur in [the dilation formula](CartanDilation.md).

Let \(G\) be connected reductive over a nonarchimedean local field of characteristic zero. Fix coherent orbital measures for a kernel \(P\), a normalization \(N\), and representatives \(x_i\) of the regular centralizers. Use a closed subgroup \(A\) acting trivially on the Lie algebra, with compatible measures on \(A\) and \(A\backslash G(F)\). A compact open cutoff \(U\) on the quotient has a nonnegative continuous compactly supported lift \(b\) whose average along \(A\) equals \(1_U\).

For any lift, including a signed one, and a regular semisimple \(x\), put \(T=G_x(F)\) and \(\mathfrak t=\mathfrak g_x(F)\). The function `fixedCutoff` is the complex value of
\[
 w_{b,x}(Tp,Tq)=\int_T b(p^{-1}tq)\,dt.
\]
For tests \(f,g\) on the Lie algebra, `fixedCutoffPair` gives
\[
 J_{b,x}(Z)= |D^G(Z)|_F
 \int_{(T\backslash G(F))^2}
 f(\operatorname{Ad}(p^{-1})Z)\,g(\operatorname{Ad}(q^{-1})Z)\,
 w_{b,x}(Tp,Tq)\,d\dot p\,d\dot q
\]
at regular \(Z\in\mathfrak t\) and is zero elsewhere. The quotient measures are those of \(x\) throughout.

`FixedCartanTraceStatement` asserts absolute convergence of the inner integral at every regular \(Z\). At every \(Z\) the unfolded orbital term equals \(N.b(x)J_{b,x}(Z)/N.a\). Each density for the chosen representatives is integrable against the self-dual Cartan measure, and
\[
 K_U(f,g)=\sum_i |W(G,x_i)|^{-1}\frac{N.b(x_i)}{N.a}
 \int_{\mathfrak g_{x_i}(F)} J_{b,x_i}(Z)\,dZ.
\]
The Weyl orders here are the rational orders `weylOrder`. The identity is for each compact open truncation separately.
