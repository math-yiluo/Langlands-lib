# Transport of the local L-order

The pairs in Proposition 4.5.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, involve tensor products with one conjugated factor. Comparing their orders as in the proof of Lemma 1.7.3 calls for two changes of coordinates. This module derives their effect on the L-factor for the common-closure model.

For a Weil automorphism preserving the norm character, `pairL_conjugate` proves equality of the local L-functions of a Weil–Deligne pair and its precomposition. The norm determines degree, so the preimage of inertia is inertia. The new Frobenius lies in the original inertia coset. Transport of the Euler polynomial and equality of the resulting operators on inertia-fixed monodromy kernels give the claim.

`artinConjugateEquiv` implements the same precomposition on Artin factor pairs for two GL L-representations related by that change of Weil variable. The geometric norm diagonal is unchanged and the two actions on the upper root subgroup agree, so differentiation gives equal monodromies. The identity on the dual coordinate space then intertwines the two resulting pairs. This yields `artinOrder_conjugate` for their signed meromorphic orders at one.

`artinOrder_reindex` allows any bijection between the two finite coordinate sets that matches all matrix entries. The bijection identifies their cardinalities and its inverse permutation matrix intertwines the full actions. The conclusion follows from `artinOrder_congr`. Neither comparison needs a choice of parity.
