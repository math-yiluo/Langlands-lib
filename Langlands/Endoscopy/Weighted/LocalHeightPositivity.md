# Positivity of local Iwasawa heights

This derives the positive orthogonal family used for local weights in
Halleck-Dubé §16.1. It uses the integral model, Levi directions and
invariant real coordinates. The field may have positive characteristic.

`rootMultiplicity` is the dimension of the ambient geometric weight
space indexed by an absolute root. It is positive by `ambient_roots` and
the finite dimensional characterization of roots. In `RadicalModel.form`
we evaluate the determinant character on a real vector of the fixed Levi
space. By `LocalRadicalCharacter` its restriction is a sum over geometric
characters. The support lies in the finite image of the injective absolute
root map, since a zero character or a zero dimensional weight space gives
zero. Thus `form_eq_sum` expresses the form as a finite sum over absolute
indices whose relative root belongs to the chamber. The summands are the
multiplicities times the inner products with the relative roots. Multiple
indices giving the same relative root each contribute.

For adjacent chambers $P,Q$ with normal $v$ simple for $P$, write $d_P,d_Q$
for the two forms. A root in both chambers has the same contribution to
each form. By `ChamberWall.changed_pos`, a root in $P$ alone is strictly
positive on $v$, and one in $Q$ alone is strictly negative on $v$ by
symmetry. At least one relative root changes sides since the chambers
are distinct, and it has an absolute index. This gives
$d_Q(v)<d_P(v)$ in `form_lt`.

Let $Y=-H$ and $\Delta=Y_P(g)-Y_Q(g)$. Use a factorization for $Q$ to
write $\Delta=-H_P(n)$ for $n$ in its radical. `form_sub_nonneg` gives
$d_P(\Delta)\geq 0$ by the determinant inequality. Interchanging the
chambers gives $d_Q(\Delta)\leq 0$. The common wall argument gives
$\Delta=t v$, so $t(d_P(v)-d_Q(v))\geq 0$ and $t\geq 0$. This proves
`LocalLieFamily.positive_chamberHeight`. Combined with local integrability
it yields `admissible_of_integral` for arbitrary coefficients on the Levi
classes of the regular parameter.
