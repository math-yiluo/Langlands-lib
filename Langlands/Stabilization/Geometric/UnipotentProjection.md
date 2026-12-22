# Central projection of the unipotent return relation

`UnipotentProjectionStatement` isolates the projection step in Arthur,
*A stable trace formula. I. General expansions*, §2, pp. 29–33. It links
the raw coefficient relation on p. 33 to the sums in (2.8), using the
normalization of §1 (1.4), pp. 18–19. This is a derived implication.

Fix the original places $V$, the enlarged level $S$, a family of proper
Levis with Weyl orders, and $\gamma\in\Gamma_{\rm unip}$ at $V$. Use
finite families of rational orbital measures as in `UnipotentLifts`.
Write $a(x)$ for the raw coefficients at $V$ for the ambient group and
$p(x)$ for their measures' coordinates at $\gamma$. Assume
$a_{\rm ell}(\gamma)=\sum_x a(x)p(x)$.

At $S$ take a family for each $M$, including $G$. For a label $y$ let
$b_M(y)$ be its raw coefficient, $q_M(y)$ the measure ratio, $e_M(y)$
the original orbital index and $k_M(y)$ the added class. The two classes
must factor the enlarged class. Write $l_G$ for the indicator of $\gamma$
and $l_M$ for the adjoint restriction of $\gamma$ for a proper Levi. The
hypotheses at $S$ require `EllipticInputs` and, for each $l_M(e)\ne 0$
and every added class $k$, the projection identity
$$
a^M_{\rm ell}(e\times k)=
\sum_{y\,\colon\,\operatorname{orbital}(c_y)=e\times k} b_M(y)q_M(y),
$$
where $c_y$ is the enlarged class.

Let $w_G=1$ and $w_M=|W_0^M|/|W_0^G|$ for proper Levis. The raw input is
the relation of the form obtained in `UnipotentReturnStatement`, with
the full group separated,
$$
a(x)=\sum_M w_M\sum_y b_M(y)\rho_M(y) I_M(y,x).
$$
Here $\rho_M$ is the raw unit integral and $I_M$ the induction matrix.
For each $y$ assume the following compatibility, independent of $b_M$,
$$
\rho_M(y)\sum_x I_M(y,x)p(x)=
l_M(e_M(y))q_M(y) R_M(k_M(y)).
$$
The level supplies the normalized unit integral $R_G$ by evaluation
on `unit` and the weighted values $R_M$ by `r` for proper Levis.

Then `UnipotentFormulaAt` holds at $\gamma$. Every row with
$l_M(e)\ne 0$ has finite support in the added elliptic classes and
$$
a_{\rm ell}(\gamma)=\sum_M w_M\sum_e l_M(e)
  \sum_{k\in\mathcal K_{\rm ell}^V(M,S)} a^M_{\rm ell}(e\times k) R_M(k).
$$
This conclusion concerns the elliptic coefficient. Applying it to the
ordinary expansion requires a separate comparison with the invariant
coefficient. Construction of the families, the raw return identity and the
measure compatibilities are inputs to the implication.
