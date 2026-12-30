# Word vectors of a chart whose simple reflections scale its root vectors

Let $C$ be a chart on the roots $R$, with pinned group over the separable
closure $\Omega$ of the local field $F$, and let $m$ be Kostant root maps with
unit coefficients for its pinning. Write $X_l$ for the raw root vector of $C$
at the root with index $l$. The property `Chart.ReflectionScaling C m` says the
following. Let $j$ be a simple root and $c\in\Omega^\times$ with pinned vector
$e_j=c\,X_j$. Then for every root $l$, conjugation by the simple lift $n_j$ of
$m$ sends $X_l$ to $\theta\,X_{s_j l}$, where
$\theta\,c^{\langle l,j^\vee\rangle}$ has valuation zero.

Under this property, `leadingAbsolute_of_reflectionScaling` proves the
conclusion of `LeadingAbsoluteStatement` for $C$, with that statement as a
hypothesis. It reduces to `leadingAbsolute_of_scaled` in
`LeadingAbsoluteScaled`.

## Valuations of units

- `unitOrd` from `LeadingAbsoluteShift` is the real-valued additive
  valuation on the units of $\Omega$. Its coercion to `WithTop ℝ` agrees
  with the original valuation by `coe_unitOrd`, used in `ord_unit`.
- `exists_rat_unitOrd` shows that the valuation of a unit is rational. The unit lies in a
  finite Galois subextension, and the valuation there takes values in
  $\tfrac1n\mathbb Z$.
- By `isUnit_natCast_separableClosure`, a natural number that is invertible in the
  residue field is invertible in $\Omega$. The characteristic of $F$ is $0$ or
  that of the residue field.

## Linear forms and simple factors

- By `Chart.exists_simple_values`, rational values prescribed on the simple roots
  extend to a linear form $\psi:D.X\to\mathbb Q$. The simple roots are linearly
  independent, so the values define a homomorphism on their span. It extends to
  the character lattice because $\mathbb Q$ is divisible, hence injective by
  Baer's criterion (`Module.Baer.of_divisible`). The Levi coordinates then
  transport it to $D.X$.
- By `Chart.exists_simple_factor`, each pinned simple root vector is a nonzero
  multiple of the corresponding raw root vector. Both are nonzero vectors in
  the same root space, which is one-dimensional
  (`PinnedOrbit.finrank_rootSpace`).

## Word vectors

`Chart.word_scaling` works by induction on a word $w$ of simple roots. Suppose
$e_j=c_j X_j$ with $\operatorname{ord}(c_j)=\psi(\alpha_j)$ for a linear form
$\psi$. Then the word vector $\operatorname{Ad}(n_w)e_j$ is $e\,X_l$, where $l$
is the root $w\alpha_j$ and $\operatorname{ord}(e)=\psi(\alpha_l)$. In the
inductive step the valuation changes by
$\operatorname{ord}(\theta)=-\langle l,a^\vee\rangle\operatorname{ord}(c_a)$.
This matches $\psi(s_a\alpha_l)-\psi(\alpha_l)$, because
$s_a\alpha_l=\alpha_l-\langle l,a^\vee\rangle\alpha_a$.

`Chart.exists_scaled_words` chooses, for every root $a\in R$, a word reaching it
from a simple root (`SplitExistence.exists_weylWord_root`). The factors
$c_j$ come from `exists_simple_factor`. Their rational valuations are extended
to a linear form by `exists_simple_values`. The result is a system of words on
$R$ whose word vectors are $c_a X_a$ with $\operatorname{ord}(c_a)=\psi(a)$.
This is exactly the hypothesis of `leadingAbsolute_of_scaled`.
