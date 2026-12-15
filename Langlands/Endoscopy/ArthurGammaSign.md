# The sign of the quotient of two modified gamma factors

`Langlands.Endoscopy.LocalFactor.gammaSign` proves `GammaSignStatement` from
[ArthurGamma](ArthurGamma.md). Write $f_i(s)=L_i(1+s)$ and let $m_i$ be its
finite Laurent order at zero. The quotient of Arthur's modified gamma factors
extends holomorphically to zero with value $(-1)^{m_1-m_2}$.

Apply `reflection` to each meromorphic germ $f_i$. This gives functions $g_i$
analytic at zero with $g_i(0)=(-1)^{m_i}$ and
$g_i(s)=f_i(s)/f_i(-s)$ on a punctured neighbourhood. In particular,
$g_2(0)\ne 0$, so `AnalyticAt.div` makes $g_1/g_2$ analytic at zero. Its value is
$$
\frac{(-1)^{m_1}}{(-1)^{m_2}}=(-1)^{m_1-m_2}\in\{1,-1\}.
$$
Here `zpow_sub₀` gives the equality for integer exponents, including negative
orders at poles, and `neg_one_zpow_eq_ite` gives the sign by parity.

To identify this extension, restrict to a punctured neighbourhood where both
reflection identities hold, $D_i(1-s)=L_i(1-s)$ for both indices, and the
ordinary gamma factors satisfy $\gamma_1(s)=\gamma_2(s)\ne 0$. Cancelling the
common ordinary factor and applying `arthurGamma_div_ordinaryGamma` twice gives
$$
\frac{\gamma_{A,1}(s)}{\gamma_{A,2}(s)}
=\frac{\gamma_{A,1}(s)/\gamma_1(s)}{\gamma_{A,2}(s)/\gamma_2(s)}
=\frac{L_1(1+s)/L_1(1-s)}{L_2(1+s)/L_2(1-s)}
=\frac{g_1(s)}{g_2(s)}.
$$
This proves `ExtendsAtZero` without assigning a special value to either
original factor at zero.

This is the analytic step of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§1.7, pp. 25–26, Lemma 1.7.3 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The formal statement assumes the dual L-factor identities and ordinary gamma
comparison that the source obtains from conjugate self-duality and the common
infinitesimal parameter.
