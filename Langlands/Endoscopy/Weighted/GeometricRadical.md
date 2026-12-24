# Recognizing rational radical elements from the Lie orbit

This descent argument for the transverse calculation uses the dynamic parabolic of a cocharacter $\chi$. Write $U$ for its unipotent radical and $L$ for the centralizer of $\chi$. Work over a Galois extension $K/F$, possibly infinite.

Suppose the stabilizer of a rational Lie point $z$ in $G(K)$ is contained in $L(K)$, the condition `StabilizerInLevi`. For $g\in U(K)$, the condition `RadicalStep` asks that $\operatorname{Ad}(g^{-1})z$ be Galois fixed. For every $\sigma$, the element $\sigma(g)g^{-1}$ then fixes $z$. It belongs to both $U(K)$ and $L(K)$, hence is the identity by uniqueness of the cocharacter limit. This proves `RadicalStep.fixed`.

## Descent of a homomorphism

`descend_root_hom` starts with a homomorphism from $\mathrm{SL}_2(F)$ to $G(K)$. Suppose the upper and lower unipotent matrices give radical steps in two possibly different parabolics, with the same rational $z$ and the required stabilizer inclusions. Both types of transvections have fixed image. Since they generate $\mathrm{SL}_2(F)$, the whole map lands in the fixed subgroup. Galois descent for affine points then gives a homomorphism into $G(F)$. The rational images of the two root groups belong to their respective rational radicals by descent through the monomorphisms representing the unipotent subgroups.

## Stabilizers in a local Lie family

At a `ToralCell`, the Lie point from the Levi has weight zero for $\chi$. Thus $\chi$ factors through its full scheme centralizer, a torus. Commutativity puts this centralizer in $L$, and the affine adjoint criterion gives the geometric stabilizer inclusion. The inclusion persists under rational conjugation by $L(F)$. Applying these facts to the chart faces gives `LocalLieFamily.stabilizerInLevi` at every Levi translate of every class point, without any integrality test on the translate.
