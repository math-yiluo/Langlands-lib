# Projective terms for compact relative cochains

Fix a compact type $\tau$, and write $B$ for the compact Levi and $\mathfrak b$ for its complexified Lie algebra. The term `compactTerm` in degree $n$ is the module induced from $\bigwedge^n(\mathfrak k/\mathfrak b)\otimes\tau$ to the intermediate pair $(\mathfrak g,B)$. Projectivity follows from `LeviInduced.projective`.

The linear equivalence `compactTermEquiv` first restricts a morphism to the inducing vectors by `LeviInduced.arrowEquiv`. Tensor–Hom adjunction then moves the type vector into the coefficient Hom space. Finally `cochainsEquivTangentIntertwiners` identifies the resulting equivariant exterior map with a relative cochain. On a tuple of compact Lie algebra elements and a type vector, this cochain evaluates the original morphism at `compactSymbol`, the generator built from their projected wedge and the vector. This formula gives an extensionality criterion for morphisms out of the term.
