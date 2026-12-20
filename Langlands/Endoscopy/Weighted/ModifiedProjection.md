# Projection and restriction of a modified chamber family

`ModifiedProjectionStatement` gives three Euclidean identities for using
the root factors of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195, with the centralizer height
comparison in `CentralizerWeight`. The restriction to a face is motivated
by the parabolic terms in Arthur, *The local behaviour of weighted
orbital integrals*, §5 (5.5)–(5.7), pp. 248–249, and §6 (6.1)–(6.2),
pp. 250–251. The statements allow arbitrary real parameters in place of
the logarithms. They do not construct a correspondence of roots for a
given group.

* In `ProjectModificationStatement`, $b\subseteq a$ are Levi spaces of
  $R'$ and $R$ respectively. The negatives of $H',H$ are positive
  orthogonal sets and the heights satisfy `HeightsUnder`. For every index
  $i$ the centralizer root $\alpha_i$ and twisted root $\beta_i$ satisfy
  $\operatorname{pr}_b\alpha_i=c_i\operatorname{pr}_b\beta_i$ with
  $c_i\geq 0$, as specified by `ProjectsRoots`. The claim is `SignedUnder`
  after modifying $H$ by $\alpha_i,t_i$ and $H'$ by $\beta_i,c_i t_i$.
  For a nonzero projection the sign of $\alpha_i$ is forced in each
  refining chamber by the sign of $\beta_i$ at the regular point in $b$.
  A zero projection contributes zero on both sides. To obtain the two
  positive systems, use the positive part of $t$ with the original
  heights and the negative part with zero heights. For each of the two
  modifications positivity of the negatives follows from the one-sided
  formula of `RootWeight` by a common translation.
* `RestrictProjectionStatement` uses the two faces $Q',Q$ defined by
  one point $x\in b$. For any pair satisfying `SignedUnder`, each height
  restricted by $S\mapsto Q'\cup S$ or $S\mapsto Q\cup S$ gives the same
  signed comparison for the Levi systems. Indeed, perturb $x$ a small
  positive distance in the direction of a regular point for the first
  Levi. This keeps the signs outside the Levis and adds precisely the
  Levi signs on the vanishing roots. The two positive systems restrict
  by `isPositiveOrthogonalSet_face`.
* `RestrictModificationStatement` compares two Levi weights for any face
  $Q$ of $R$. One first modifies the heights and then restricts. The
  other first restricts and then modifies with the sublist `retained`
  of indices for which $\alpha_i$ is a Levi root. For every omitted index
  the sign is fixed on all chambers above $Q$. The two families thus
  differ on chambers by a single translation. The regular line formula
  in `ChamberWeight` removes that translation even for signed parameters.

This module states the identities without proof.
