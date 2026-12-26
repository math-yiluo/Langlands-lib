# Finite support of the signs in the adelic geometric class

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§5.1–6 and 9.1–2, uses a product of local centralizer signs. `SemisimpleSignSupportStatement` gives its existence for every member of the geometric adelic class of a `SemisimpleDatum`.

`adelicBase` is the scalar extension of the ambient group to the adele ring. `adelicPointCentralizer` is the full centralizer functor of the section corresponding to an adelic point. For a point of the indicated geometric class this functor is represented by a reductive group scheme over the adele ring. Its evaluations at all finite places are isomorphic to the corresponding neutral centralizers. At all but finitely many of those places the neutral centralizer is quasi-split and its sign is one. The exceptional set may depend on the point.

The statement concludes `FiniteSigns` for the entire geometric class and characterizes `classSign` by the product at every representative. A rational representative is unnecessary. The geometric adelic conjugacy identifies the centralizer after faithfully flat base change with an extension of the reference centralizer, bringing it within the scope of `AdelicReductiveModelStatement`.
