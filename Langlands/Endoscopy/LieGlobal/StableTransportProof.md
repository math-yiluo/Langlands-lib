# Descent of the centralizer isomorphism

Convert the geometric conjugator to a section of $G_K$. By `GeometricLie.upper_smul_iff` its action carries the scalar extension of $X$ to that of $Y$. Formation of the represented centralizers commutes with field extension. Pulling the representative at $Y_K$ back by the inner automorphism therefore gives another representative at $X_K$. Uniqueness of representatives gives an isomorphism over $K$ with the required restriction.

If $g,h$ both carry $X_K$ to $Y_K$, then $h^{-1}g$ fixes $X_K$. By `GeometricLie.upperMap_centralizer` it comes from $T(K)$. Conjugation by this section acts trivially on the commutative group scheme $T_K$. Hence the two inner automorphisms restrict to the same morphism on $T_K$.

Galois conjugation sends a conjugator to another such conjugator, since the extended vectors are fixed. The restriction just proved is thus unchanged. Naturality of the descent isomorphisms and `descentBasePoint_innerIso` verify the descent equation after composing with $j_K$, which is a monomorphism. Apply `Descent.GaloisHom.iso` and use faithfulness of field extension for uniqueness.

Finally each $\chi_K$ intertwines the inner automorphism of $G_K$ with an inner automorphism of the commutative target, hence with the identity. Composing the restriction equation with $\chi_K$ and using faithfulness again proves the asserted equality over $k$.
