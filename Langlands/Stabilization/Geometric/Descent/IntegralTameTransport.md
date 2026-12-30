# Integral lifts and tame transport

Let $q$ be a central quotient by an induced torus over a characteristic-zero nonarchimedean local field. In `integral_descendant_transport`, $g$ belongs to the integral subgroup $K$ of a reductive model, and $q(g)$ is semisimple with unit generalized Weyl discriminant. The theorem applies to any closed embedding $j$ whose range is the inverse image of the neutral centralizer of $q(g)$.

If $q(a^{-1}ga)$ has an integral lift $b$, then $z=a^{-1}ga b^{-1}$ belongs to the central kernel. Consequently the two factors of $z$ commute. They lie respectively in a conjugate of $K$ and in $K$, both compact. `compact_subgroup_mul` puts $z$ in a compact subgroup, and `mem_maximalCompact_of_central` then puts it in $K$ by maximal compactness. This proves $a^{-1}ga\in K$ for the original lift $g$.

`Singular.integralJordan` gives an integral prime-to-residue-characteristic part $s$ of $g$. Closedness of $K$ implies $a^{-1}sa\in K$. By `descendant_tame_part` the range of $j$ is the neutral centralizer of $s$. This is the neutral fixed group of the inner automorphism by $s$, so `finiteOrderFixedReductive` supplies its connected reductivity. An integral lift of $s$ extends the automorphism to the model.

`Singular.tameTransport` now gives the integral model with integral subgroup $j^{-1}(K)$. The defect $a^{-1}sas^{-1}$ belongs to $K$, hence its extension belongs to the unramified integral subgroup. The coset of $a$ is Galois stable because $a$ itself is rational. Transport gives $a=j(d)c$ over the separable closure with $c\in K$. Since $j$ is a monomorphism, $d$ is fixed by every Galois automorphism. Affine Galois descent gives the required rational factorization.
