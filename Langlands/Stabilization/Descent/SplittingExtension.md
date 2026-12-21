# Comparison and stability at a smaller set of places

`SplittingExtensionStatement` records two consequences of the splitting
formulas of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.2.3–2.5, pp. 780–787. It uses `splittingContract` for
the linear map $k\otimes d\mapsto r(k) I(d)$, so the choice of a tensor
expansion at the larger set of places is immaterial.

## The residual term

`SplittingDiscrepancy` concerns one fixed ambient class. The finite index
set collects Levis and the classes above this class. The distinguished
index `top` is the ambient group itself with the given class and has weight
one. The other weights represent Weyl group ratios. For each index the
first tensor factor concerns the omitted places $S\setminus V$, the second
concerns $V$. The map $I$ induces the second factor to the ambient group.

Let $D_i$ and $E_i$ denote the ordinary and endoscopic tensors at $S$.
Assume their equality at every proper Levi. Assume the ordinary splitting
of $a$ at $V$ and the expansion of $e$ at $V$ by the endoscopic tensors
with an additional term $C$, as in the computation ending on p. 786.
Then
\[
 e-a = C + \operatorname{splittingContract}(r_{\rm top},I_{\rm top})
                 (E_{\rm top}-D_{\rm top}).
\]

* With $C=0$, comparison at $S$ implies comparison at $V$, as in VII.2.5(i).
* In the quasi-split inner case the convention identifying the endoscopic
  and ordinary distributions at both sets of places forces $C=0$. Applied
  to the difference between the stable coefficient and its proposed
  expansion, this is the final cancellation in VII.2.4.

## Stable tests and hyperspecial choices

`SplittingStableExtension` concerns VII.2.5(ii). Assume $V\subseteq S$.
Use `Langlands.Endoscopy.SimultaneousTransfer.Tests` with stable orbital
families for the ambient and Levi test spaces at $V$. The linear maps
$c_i$ from ambient tests to Levi quotients kill the ambient stable kernel.
Thus their transposes model induction of stable distributions. With
weights as above, assume the stable splitting formula for $a(k')$ on
ambient tests for every admissible choice $k'$.

The level data model the conjugacy argument of p. 787. The group actions at
$v$ represent conjugation by the adjoint groups of the ambient group and
of the Levi, and `cut` represents intersection with the Levi. The set
`allowed` restricts levels to the admissible choices in good position.
Values at places in $V$ may be dummy values. Fix one admissible $k$.

* Outside $S$, assume that conjugacy to $k$ passes to conjugacy of the Levi
  intersections, the property cited there from II.4.2 (3). Assume that each
  tensor $D_i$ at $S$ is unchanged under these Levi conjugacies outside $S$.
  Its second factor is a functional on the stable Levi quotient.
* On $S\setminus V$, assume invariance of the stable weighted forms $s_i$
  under ambient adjoint conjugacy as in VII.2.2 (1).

Then a **single** functional on the ambient stable quotient pulls back to
$a(k')$ for every admissible $k'$ conjugate to $k$ at every place outside
$V$. This gives stability and independence of the representative of the
level conjugacy class. These implications use the splitting expansions,
inductive comparisons, and local compatibility and invariance hypotheses
explicitly. They do not construct the geometric data.
