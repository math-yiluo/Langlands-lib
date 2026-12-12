# The real fixed Lie algebra at a rank-one Cartan wall

Let \(H\) be the Cartan subgroup of a \(\theta\)-stable real Cartan algebra
\(\mathfrak h\), and let \(\alpha\) be a real root with split triple
\((H_\alpha,E,F)\). `IsRankOneCartanWall α b` expresses the condition that
the adjoint root character of \(b\in H\) has value one exactly for
\(\alpha\) and \(-\alpha\). This is the single real root pair in
Harish-Chandra's semiregular local setting.

`mem_fixedSubalgebra_iff_rankOneCartanWall` gives the real fixed Lie algebra
in the form
\[
  \bigl\{Z+uE+vF+yH_\alpha :
     Z\in\mathfrak h,\ \alpha(Z)=0,\ u,v,y\in\mathbb R\bigr\}.
\]
The proof uses a weight basis for the complexified Cartan. In that basis the
adjoint action of \(b\) has eigenvalue one on the zero weight space and the
two opposite root spaces. A fixed vector can have nonzero coefficient only
at those weights. Taking real coefficients gives a Cartan vector and real
multiples of \(E\) and \(F\), since each opposite root space is
one-dimensional over \(\mathbb C\). Subtracting
\(\tfrac{\alpha(Y)}2 H_\alpha\) from a Cartan vector \(Y\) puts it in the
root kernel. Conversely every summand is fixed by the Cartan element.

The module also verifies the `IsSl2Triple` brackets for the real root triple.

Reference: Harish-Chandra, *Invariant eigendistributions on a semisimple
Lie algebra*, Publications Mathématiques de l'IHÉS 27 (1965), Lemma 18.
