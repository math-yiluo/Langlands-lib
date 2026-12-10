# Real and local factors of regular adelic class fibres

`regularAdelicFibreEquivalence` describes the ordinary adelic classes in a
regular rational stable class with a fixed, geometrically matching away
conjugacy class. Their indices are the product of those for the ordinary real
classes and the ordinary classes at \(p\). This is the index decomposition for
the comparison of the adelic orbital sums with the point-counting formula in
Kottwitz, *Inventiones Mathematicae* 108 (1992), §§3–5.

`hasStableLocalComponents_split` identifies stable local components under the
adelic split. At \(p\) a coefficient isomorphism between the two algebraic
closures carries the completion map to the chart embedding, preserving the
conjugacy condition. At the other places the projection of the away entry is
the corresponding component of the original finite adelic point.

For each real and \(p\)-adic representative, the inverse adelic split combines
the \(p\)-adic representative with the fixed away point. This gives an adelic
class with the prescribed local stable components. Conjugacy projects to each
factor, so distinct pairs give distinct classes. Every class in the fibre has
a representative with the required real and \(p\)-adic stable components, and
its away component is conjugate to the fixed entry. Combining the conjugators
in the finite split gives surjectivity.
