# Tamagawa comparison across the neutral component

`Langlands.Stabilization.Descent.TamagawaComparisonStatement` extracts the
two decompositions of volume in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.13, pp. 907–910. Write \(I=I_\star\)
and \(H_0=\bar G_\star\). The finite set \(V''\) enlarges \(V\) as on p. 909.

* `G` and `H` model \(I(F)\) and its finite-index normal subgroup \(H_0(F)\).
  `L` models the rational elements integral outside \(V''\).
  The hypothesis \(H\vee L=G\) follows from (3). The group
  \(L/(H\cap L)\) models \(\Xi_I/\Xi_{H_0}\).
* The finite measure `μ` on `X` models the quotient measure on
  \(\Xi_{H_0}\backslash I(F_{V''})/A_{H_0}\) using \(di\) and \(da_{H_0}\).
  The preceding group acts measurably and preserves `μ`. The set `t` is
  a fundamental domain for this action.
* `c` models the component map \(I(F_V)\to C=(I/H_0)(F_V)\).
  Thus the local index at \(V\) is \([\texttt{J}:\ker c]\).
  By (2), all components at the extra places are attained. Their product
  group is `Z`. The projection `p` to \(\operatorname{im}c\times Z\) has
  measurable fibres. Right translation by a lift of each component gives
  the assumed measure-preserving map on `X` over that translation.
* Write \(v_H\) for the volume of the neutral double quotient with \(dx\)
  and \(da_{H_0}\). The restriction of the local measures gives
  \(v_H=\mu(p^{-1}(1))\,|C|\,|Z|\). The map `r` models restriction on
  invariant character groups in (1), with
  \(x=|\ker r|/|\operatorname{coker} r|\).
  With the common compact volume \(\kappa\) of (6), formulas (4) and (5)
  give the inputs \(\tau_H=\kappa v_H\) and \(\tau_I=x\kappa\mu(t)\).

The conclusions are (7) and the lemma on p. 908,
\[
\mu(t)=[G:H]^{-1}|C|^{-1}[J:\ker c]\,v_H,\qquad
\tau_I=\tau_H x [G:H]^{-1}[J:\ker c]|C|^{-1}.
\]
This implication uses the quotient action, local measure restrictions,
compact volume agreement and split-centre normalization as inputs. It
does not construct Tamagawa measures or establish (2)–(6) for adelic groups.
