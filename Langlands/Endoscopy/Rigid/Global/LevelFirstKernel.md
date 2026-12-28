# Finiteness of the kernel of the principal map

For a number field $F$, a system of lifts and an index $i$, the kernel of
`LevelFirst.compare` is finite. This is the finiteness input in the
injectivity part of Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, Lemma 3.5.3. Here we prove it for the
map with source the group of continuous global crossed homomorphisms itself.
The argument uses specialization and the Chebotarev density method of
`GlobalVanishingLevel`.

Write $P=P_i(\bar F)$ and $\Gamma=\operatorname{Gal}(\bar F/F)$. If
$z$ is in the kernel, the pair $(j\circ z,1)$ is the total coboundary of
an adelic point $a$ of the first torus. Its second component gives $f(a)=1$,
so `isogeny_eq_one_iff` writes $a$ as the image of a geometric adelic
band point. Evaluate this point at the chosen lift of a place $v$ and use
`LevelPoints.extendEquiv` to identify the result with a point $p_v$ of $P$.
Specialization of $j$ agrees with the local torus embedding after extending
scalars, as checked on characters in `specialize_principalEmbed`. The first
component of the coboundary identity and equivariance now give
$z(d)=d p_v/p_v$ on the image of the local Galois group. This proves
`locally_principal`.

Since $P$ is finite and discrete, the common stabilizer of its points is
open. Choose an open normal subgroup $U$ of $\Gamma$ inside it. For $u\in U$,
$U\cap z^{-1}(\{z(u)\})$ is an open neighborhood of $u$. By
`exists_conj_decomp_mem` this neighborhood contains $tdt^{-1}$ with $d$ in a
finite-place decomposition group. Normality gives $d\in U$. Local principality
gives $z(d)=1$, and the crossed homomorphism identity with the trivial action
of $U$ gives $z(u)=z(tdt^{-1})=t\cdot z(d)=1$.

Consequently $z$ is constant on each coset of $U$. In `finite_ker` the
values at chosen representatives inject the kernel into the finite function
space $\operatorname{Map}(\Gamma/U,P)$. The same $U$ works for every $z$.
