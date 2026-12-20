# Paired extensions on a maximal classical Levi

`PairedExtensionStatement` is a conditional form of Lemma 6.3.1 of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
pp. 106–107. The normalization is the twisted identity on the Levi in
§1.10, p. 30. The parameters, Whittaker normalization and distributions
use §§1.4–1.6, pp. 18–23. For the induction hypotheses see Hypothesis
1.10.4 and §6.1, pp. 103–104. The pointwise maps are intended also for
§§6.4–6.5, especially pp. 109 and 117–118.

## Parameters and models

The ambient key is \(t=(G,\psi)\) in a `Classification.LocalSystem`.
The `PacketTable.Presentation` has one GL block \(b\), so it gives the
residual key \(x\) and the decomposition into \(b\), the residual
parameter and the conjugate dual of \(b\). Its balance is
\(N_G=N_x+2k\). `BlockImage` uses a group \(Y=G_1\) of degree \(k>0\)
over the same coefficient field and its parameter \(\psi_1\). In the
catalog the GL block is an irreducible conjugate-self-dual Arthur
representation. In the standard coordinates its class is the class
of \(\psi_1\) twisted by a specified bounded Weil character, which can
be trivial. This allows a scalar character in the comparison with
\(\xi\circ\psi_1\) on p. 107. Conjugation uses `quadraticAction` in
the unitary case and ordinary duality otherwise. Neither of the two
special linear factors has to act trivially.

The two strictly smaller degrees give access to the character relations
in `LocalSystem.PacketInput`. `Formulas` uses the principal GL chart at
\((Y,\psi_1)\) for the fixed GL representation and the full residual
packet at \(x\). A `Model` supplies product coordinates for the standard
parabolic, the lift, and admissibility and irreducibility of each actual
external tensor product \(\pi\boxtimes\rho_c\). Each \(c\) is a **full**
residual isomorphism class in the support. The normalized intertwiner
and the paired extension \(E_c\) are the two fields of one
`ParabolicModel.Operator`. The intertwining direction uses inverse
pullback. There is one \(E_c\) for all occurrences with label \(c\).

## Tests and matching

Write \(a=s_{\psi_0}\), \(\chi_j\) for the full component pairing
at occurrence \(j\), and \(m\) for the residual row index. In the
chosen coordinates `Model.trace` is
\[
 m^{-1}\sum_j\chi_j(a)\,
 \operatorname{tr}\big(E_{c(j)}
        (\pi\boxtimes\rho_{c(j)})(f\otimes h)\big).
\]
It uses Schwartz–Bruhat tests, the product of the two specified Haar
measures, and second countability of the two groups. Characters in the
separate variables use those same measures. Connected tests are extended
by zero. The index is two on the even orthogonal row, one elsewhere,
including the same convention on each endoscopic factor. At the formal
split \(\mathrm O_0\) endpoint the row index remains two. Interpreting
point-index data there requires the rescalings of
`Classification.LocalIndex` or an equivalent comparison.

* `ResidualIdentity` uses the lift of \((1,\epsilon)\), with \(\epsilon=1\)
  or an outer involution. For a test \(h\) on the component prescribed by
  \(s\), the Levi input is \(f\otimes L_{\epsilon^{-1}}h\), where
  \(L_z h(y)=h(z^{-1}y)\). The defining identity equates this trace
  with \(\Theta_\pi(f)\) times the sum of the ordered endoscopic
  values on a matching tensor decomposition. A match must exist for
  each such \(h\). Single tensors use ordinary ECR2. For any other
  permitted length, including zero if permitted, `TensorRelation`
  explicitly requires ECR2 for a match of the sum.
* `ReflectionIdentity` uses the GL chart twist and trivial residual
  action. Every GL test must have a principal match \(k\). For each
  such match and connected residual test \(h\), the right side is
  the product of the connected packet values at \(k,h\). ECR1 at
  \(\psi_1\) compares the first value with the twisted GL character.
  `Standard` supplies a Whittaker twist on the standard module, its
  involutivity, a standard projection with one-dimensional space of
  maps to the quotient, and the descent equation for the **GL chart**
  through this projection. This equation does not involve \(E_c\).

## Detection and conclusions

For even orthogonal groups `Compatible` requires component restriction
of tests, the determinant rule for the lift, and a determinant twist
on full labels with its trace rule and action on packet occurrences.
The residual equivalences implementing the twist must transport
the paired operators to each other on the common connected restriction.
This is extra coherence data. It allows recovery of the missing component
of the weighted character identity. In particular, no independence of
the restrictions of all full characters is presumed.

At a marked occurrence \(j\), the required nonvanishing is
\(\sum_{c(l)=c(j)}\chi_l(a)\ne0\). In the residual case the
\(\chi_l(s)\) on this fibre must also agree. These are explicit
detection conditions, since repeated occurrences contribute through
their combined coefficient. With \(c=c(j)\) the two conclusions are
\[
 E_c=\chi_j(s)(\pi\boxtimes\rho_c)(1,\epsilon),
 \qquad E_c=A\otimes 1
\]
for the residual and reflection lifts respectively. The models for the
two lifts are independent. The GL operator \(A\) satisfies
`TwistedGL.IsArthurDescent`, including the descent equation through
every intertwiner to the quotient. `ActsBy` asserts the operator equality,
its pointwise action on any section of the Weyl-translated induction
(`atMaximal`), and its pointwise action after the normalized map
(`paired`). These use the `CoTempered.Inducing` model of smooth sections.

The statement isolates the distributional argument of §6.3. The
realization of the catalog, groups, principal embedding and its character,
GL correspondence, standard module, parabolic coordinates and lifts
is external, as is the identification of product matches with orbital
integral transfer for these measures. The two specialized defining
identities, matching existence, extra tensor relations, determinant
coherence and fibre conditions are inputs. The statement makes no
claim of the same-degree local intertwining relation or multiplicativity.
