# Archimedean reciprocity and abelianization

`archimedeanReciprocity` proves [the archimedean reciprocity statement](Statement.md)
by pairing two instances of [`IsWeilReciprocity`](Reciprocity.md). For every finite
subextension \(E/F\) of the chosen algebraic closure, the explicit map
\(r_E:W_E\to E^\times\) is continuous for the module topology on \(E\) over \(F\),
is surjective, and has kernel \(\overline{[W_E,W_E]}\).

* [`realReciprocity_abelianization`](RealReciprocity.md) supplies the real case.
  The closure has degree two. Over the base field the map is the signed norm
  \(zj^b\mapsto(-1)^b z\bar z\), whose kernel is closed and consists of
  commutators with \(j\). Over the full closure, parity is zero and the complex
  coordinate identifies the Weil subgroup with \(\mathbb C^\times\). The map
  transports this coordinate to \(E^\times\) via `realClosureEquiv`.
* [`complexReciprocity_abelianization`](Complex.md) supplies the complex case.
  The projection is trivial, so every complex unit belongs to \(W_E\).
  Algebraic closedness makes the scalar map \(\mathbb C\to E\) bijective.
  Its continuous map on units has trivial kernel, and the commutator subgroup
  is trivial and closed.
