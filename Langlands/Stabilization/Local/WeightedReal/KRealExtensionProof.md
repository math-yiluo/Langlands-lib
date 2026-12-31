# Proof of extension from regular values

`kRealExtension` proves `KRealExtensionStatement`. The comparison follows
the local representative argument of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1 (2016), V.1.11, pp. 489–490,
equations (1)–(4). The extension uses the prescription in V.1.3, p. 475.

## Recovering values

For a selected regular index \(p\), `kRegularCover` gives a member
\(O_i\) equal to its geometric semisimple class, with \(p\) in the
corresponding locus. `kRealRegular` gives a continuous distribution
\(\delta_p\) in the summand over \(O_i\) realizing the regular evaluation.
The same result gives the span inclusion by taking the supremum over
these indices.

If \(f_i\) represents \(v\) near \(O_i\), the null condition for
\(v-\mathrm{kRegularValues}(C,f_i)\) supplies, in the component of
\(p\), a nonnegative smooth invariant function \(q\) vanishing over the
semisimple fibre of \(O_i\), such that the difference vanishes wherever
\(q<1\). Since \(p\) lies in the locus of \(O_i\), \(q(p)=0\), so the
difference vanishes at \(p\). `read_regular` uses the measured regular
evaluation formula of `kRealRegular` with the dual measure
\(\mathrm{coord}(C)\), which takes the value one on the common chosen
measure vector \(\mathrm{vector}(C)\). Consequently
\[
  F\bigl(\iota_i(\delta_p\otimes\mathrm{coord}(C))\bigr)=v(p).
\]
Testing equality on the regular span therefore gives \(v(p)=w(p)\)
for every selected \(p\). The second clause of `kRegularCover` makes
\(v-w\) null near every member of the family.

## Passing to the geometric sum

For representatives \(f_j,g_j\) of \(v,w\), the difference of their
regular values is
\[
 (v-w)-(v-\mathrm{kRegularValues}(C,f_j))
       +(w-\mathrm{kRegularValues}(C,g_j)).
\]
All three terms belong to the same null submodule. `kRealGerms` now
identifies the pairings on this summand. `agree_of_germs` uses induction
on the sum of submodules with a fixed dual measure, then extensionality
on pure tensors. This works without any direct sum hypothesis.

## Constructing the extension

Membership in `kLocalValues` supplies a representative on each member
by writing the regular family as a test value plus a null family.
For closed disjoint fibres, surjectivity in `kRealAssembly` assembles
the corresponding classwise pairings. Applying `agree_of_germs` with
\(v=w\) gives uniqueness. Sums and scalar multiples of representatives
represent the corresponding sums and scalar multiples of functionals.
Uniqueness then proves linearity and determines the extension map.
