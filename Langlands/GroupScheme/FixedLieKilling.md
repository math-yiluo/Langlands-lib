# The Killing form and fixed vectors on root lines

`Langlands.GroupScheme.FixedLieKilling` gives the Lie algebra argument used in
`FixedNeutralReductive`. Its purpose is to locate the radical of the ambient
Killing form restricted to the fixed Lie algebra. The ambient form itself can
be degenerate, as happens for a reductive group with positive-dimensional centre.

## Orthogonality to a normalizer

Let $L$ be a finite-dimensional Lie algebra over a field, and let $I$ be a Lie
subalgebra all of whose elements act nilpotently on $L$ by the adjoint action.
For $x\in I$ and $y$ normalizing $I$, `killing_eq_zero_of_normalizes` proves
$\kappa(x,y)=0$. By Engel's theorem the upper central series for the action of
$I$ on $L$ reaches $L$. It starts with $F_0=0$ and has
$F_{n+1}=\{v\mid [I,v]\subset F_n\}$. Inductively $\operatorname{ad}(y)$
preserves every $F_n$, since for $z\in I$ one has
$$
 [z,[y,v]]=[[z,y],v]+[y,[z,v]],\qquad [z,y]\in I.
$$
Thus $\operatorname{ad}(x)\operatorname{ad}(y)$ lowers the filtration. The product is
nilpotent and therefore has trace zero.

## An invariant functional on finitely many lines

Now assume characteristic zero. Let $e$ be a Lie automorphism and $f$ an
$e$-invariant linear functional vanishing on the fixed vectors. Suppose the
forward orbit of $v$ stays in a finite collection of lines. If $f(v)\ne 0$,
then every iterate has the same nonzero value. Two iterates on the same line
must therefore coincide. The sum over one resulting period of length $n>0$
is fixed and has value $n f(v)\ne 0$, a contradiction.
`eq_zero_of_finite_lines` uses this argument for a family of lines whose union
is stable under $e$.

## Application to a weight decomposition

In `mem_zero_of_orthogonal`, the grading $L=\bigoplus_a V_a$ is compatible
with brackets, and a finite family of one-dimensional spaces contains every
nonzero weight that occurs. Every space in the family has an opposite in the
family pairing nontrivially with it. Suppose $e$ sends vectors of this family
back into its union, $e(x)=x$, and $\kappa(x,-)$ vanishes on the fixed space.
Invariance of the Killing form makes this functional invariant. The preceding
argument makes it zero on all the given lines.

Decompose $x$ into its finitely supported weight components. Pairing with
$V_{-a}$ sees only the component in $V_a$, by
`Langlands.Algebra.WeightKilling.killingForm_eq_zero_of_add_ne_zero`.
This step follows the weight decomposition argument of
`Langlands.Algebra.WeightKilling.mem_center_of_killingForm_eq_zero`, using
orthogonality only to the given lines. Nontrivial pairing on opposite lines
forces every nonzero weight component to vanish. Thus $x\in V_0$. The argument
requires no periodicity of the action on $V_0$.
