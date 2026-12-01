# Restricting isomorphisms and central products to subgroups

This module contains two restriction constructions. They pass the well-matched special pairs and central product presentations of a Levi subgroup to subgroups of that Levi. Both are elementary group theory, and all groups are abstract groups without topology.

## Isomorphisms that match subgroups

Let \(G_1\), \(G_2\) be groups with subgroups \(H_1,K_1\le G_1\) and \(H_2,K_2\le G_2\). Let \(\iota\colon H_1\to H_2\) be an isomorphism. Assume `hK`: for every \(x\in H_1\), \(x\in K_1\) if and only if \(\iota(x)\in K_2\).

- `subgroupOfMulEquiv ι hK`: the isomorphism from \(H_1\cap K_1\) to \(H_2\cap K_2\) given by \(\iota\). Both are viewed as subgroups of \(K_1\) and \(K_2\) (Mathlib's `Subgroup.subgroupOf`). Its inverse is given by \(\iota^{-1}\), which matches membership by `hK` read backwards.
- `coe_subgroupOfMulEquiv`: on elements, the restricted isomorphism is \(\iota\).
- `mem_subgroupOf_subgroupOfMulEquiv_iff`: let \(N_1\le G_1\) and \(N_2\le G_2\) be further subgroups. Assume `hN`: for every \(x\in H_1\), \(x\in N_1\) if and only if \(\iota(x)\in N_2\). Then for \(x\in H_1\cap K_1\), \(x\) lies in \(N_1\cap K_1\) if and only if its image lies in \(N_2\cap K_2\).

## Central product presentations

Let `p : CentralProductPresentation ι j` (module `GenuinePowerTensor`) present a group \(E\) as a central product of groups \(G_1,\dots,G_k\). It consists of homomorphisms \(\iota_i\colon A\to G_i\) and \(j\colon A\to E\) from a commutative group \(A\), and a surjective homomorphism \(p\colon\prod_i G_i\to E\). This map sends \((\iota_i(a_i))_i\) to \(j(\prod_i a_i)\), and every element of its kernel is such a tuple with \(\prod_i a_i=1\). Let \(K_i\le G_i\) be subgroups. Let \(E'\le E\) be a subgroup with `hE`: \(E'\) equals `p.image K`, the image of \(\prod_i K_i\) (module `CentralProductSpecialPair`).

- `restrictProjection p K E' hE`: the homomorphism \(\prod_i K_i\to E'\) induced by \(p\). `coe_restrictProjection` states that it is \(p\) on elements.
- `restrict p K hK E' hE`: assume also `hK`: every \(K_i\) contains the range of \(\iota_i\). Then the restrictions of \(\iota_i\) to \(K_i\), of \(j\) to \(E'\), and of \(p\) form a central product presentation of \(E'\) by the \(K_i\). The homomorphism is surjective because \(E'\) is the image of \(\prod_i K_i\). The coefficient relation holds because it holds in \(\prod_i G_i\). An element of the kernel of the restriction lies in the kernel of \(p\). Its coefficient tuple then has entries in the ranges of the \(\iota_i\), which lie in the \(K_i\) by `hK`.

## Origin

The module `LeviMetaplecticTensorProduct` uses these constructions for Kaplan, Lapid and Zou, Lemma 4.5 and (4.8), with a refinement \(\gamma\) of the block shape \(\beta\). There \(\underline G_\gamma\) is the Levi subgroup of \(\gamma\) and \(\underline H_{\gamma,\beta}=\underline G_\gamma\cap\underline H_\beta\). KLZ use the natural isomorphism \(\iota_{\gamma,\beta}\) between the two covering groups of \(\underline H_{\gamma,\beta}\), printed p. 1065 (PDF p. 25); `subgroupOfMulEquiv` obtains such an isomorphism from the one over \(\underline H_\beta\). In (4.8) they regard \(\pi_1\otimes\cdots\otimes\pi_k\), with \(\pi_i\) a representation of the cover \(G_{\gamma_i}\) of \(\underline G_{\gamma_i}\), as a representation of the inverse image of \(\underline G_\gamma\) in \((G_{r_1}\times\cdots\times G_{r_k})/\Xi\), printed p. 1066 (PDF p. 26); `restrict` presents that inverse image as a central product of the covers of the blocks. Both constructions are derived here: the source does not state them separately. [Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
