# Comparison at one quasi-split choice

`Langlands.Endoscopy.Cover.ChoiceComparisonStatement` isolates the root,
Weil matrix and character calculations of Kaletha, *Covers of reductive groups
and functoriality*, [arXiv:2209.14357v2](https://arxiv.org/abs/2209.14357v2),
§§4.3 and 4.5, pp. 63, 65–68, especially (4.3.3), Proposition 4.5.1,
Remark 4.5.2 and (4.5.1). It is an intermediate implication from
`ComparisonRootsStatement`, `ComparisonMatricesStatement` and
`WeilEvaluationStatement`.

## Choices and parameters

Use the nonarchimedean quasi-split realization `IsQuasiSplitChoice` with the
inverse datum $D'$, so the distinguished torus point maps to $s^{-1}$.
The hypotheses specify connected reductivity, maximality on the $H$ side,
an isomorphism of the tori, splitting over the separable closure and
regularity for the roots outside $H$. The classical embedding uses a
section $s_H$. There is a root tuple with differences equal to the $a$-data,
and there are embedding witnesses $c_G,c_H$ and a parameter $a$ with
$c_H=j(a)c_G$ realizing the chosen $\Delta_{III_2}$ under the given pairing.

For **every** such matrix relation, even without identifying its pairing with
the selected value, the statement supplies coordinates for both embeddings.
For all coordinates $c_i=j(r_i)m_i s_i$, tuples with the required symmetric
root differences and corrections $s_X=j(r_1)s_H$ with $j(r_1)$ commuting
with $m_H$, the matrix ratio $(m_Hs_X)(m_Gs_0)^{-1}$ has parameter
$k=(r_G/r_H)a r_1$. This is the cancellation in (4.5.1) in a common dual
torus. Write $v_3$ for the pairing with $a$, $d=\Delta_I\Delta_{III_1}$ and
$\Delta_a=\Delta_I\Delta_{II}\Delta_{III_1}v_3$ in the inverse-datum conventions.

## Values on a fibre

`ChoiceEvaluation` uses a torus correspondence with bounded lifting. At one
common pseudo-universal lift suppose an ordinary cocycle representing $a$
evaluates to $v_3$, the cochain $r_G/r_H$ has value $v_\chi$ given by the
root tuple, and $r_1^{-1}$ has value $\eta$. If the last two labels are
$t_r,t_x$, there is a unique value $I$ of $k$ at label $t_r/t_x$, and
$$v_\chi v_3=I\eta,\qquad \Delta_a=(dI)\eta.$$
When $v_3$ gives the chosen $\Delta_{III_2}$, this specializes to the
classical product without $\Delta_{IV}$ and, on multiplying both sides by
$\Delta_{IV}$, to `deltaZero`.

For group extensions $C:E\to B$ and $P:Y\to B$ of the group of $H$-points,
take a character $\mu$ of $E$ restricting to $\chi$ on the kernel and having
value $\eta$ at the chosen lift $e$ over $\gamma_H$. Here $\chi$ denotes a
kernel character, distinct from the root data. `fibreFactor` extends $dI$
at $e$ anti-genuinely along its fibre and by zero elsewhere. For any
character $\nu$ of $Y$, `comparisonTwist` is $\mu_1(e',y)=\mu(e')\nu(y)$
on the pullback. The statement gives, on the entire fibre over $\gamma_H$,
$$\Delta_a\nu(y)=\mathrm{fibreFactor}(e')\mu_1(e',y).$$
It includes the version with $\Delta_{IV}$ and the transformation by
$\lambda^{-1}$ with $\lambda=(\nu|_{\ker P})^{-1}$ in kernel coordinates.

This calculation assumes the individual parameter matches. Constructing the
canonical covers and characters, identifying $dI$ with (4.3.3) independently
of choices, and treating auxiliary embeddings requiring a larger dual torus
and the Kottwitz–Shelstad identification of $\lambda$ are separate questions.
