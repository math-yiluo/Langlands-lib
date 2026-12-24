# Summing global parameters above a local stable class

`System.Parameters.ParameterLocalizationStatement` is the regrouping
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.12, pp. 772–774, with its geometric inputs explicit.
For a semisimple stable class \(O\) at \(V\), `fibre O` consists of
the global parameters \(\mathcal X\) with
\(\operatorname{loc}_V\mathcal X=\chi_V(O)\).
For each of \(A,A^{\mathcal E},SA\) the statement gives
\[
    \sum_{\mathcal X\in\mathrm{fibre}(O)} D(V,\mathcal X)
      =D(V,O).
\]
The assertion for \(SA\) concerns quasi-split inner indices only.
`SumsOn` requires finite support on this fibre in every equality.
The last conclusion is \(A^{\mathcal E}=A\) at parameters in the
quasi-split inner case, as in the remark after VII.1.10(3), p. 769.

`RationalLocalization` supplies the finite sum for each local
rational class from VI.2.7 (pp. 641–642) and the consequence of
VII.1.4 (p. 757) that a global rational class contributes to \(O\)
exactly when its label lies in the indicated fibre.

`EndoscopicLocalization` uses the local surjectivity of the stable
class parametrization in the quasi-split inner case (VII.1.3–4,
pp. 756–757), the commuting localization square and local fibre
finiteness for the maps of VII.1.7 (pp. 763–765), and the inclusion
given by VII.1.8(i) (p. 766). The inclusion says that every
corresponding class has the required parameter. A class with the
required parameter need not correspond to any class. Its weighted
transfer must vanish in that case, as used on p. 773. This vanishing
is a hypothesis on the **class** coefficients. There is no assumed
vanishing on each global parameter above such a class.

These hypotheses isolate the geometric identifications, support and
transfer inputs from the finite summation and dimension induction.
