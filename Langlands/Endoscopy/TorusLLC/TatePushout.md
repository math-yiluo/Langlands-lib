# Changing the kernel convention of a pushout

A `TatePushout` consists of a surjection $q:W\to G$, a homomorphism
$r:\ker q\to A$ to a commutative group with a $G$-action, and proofs
of two properties. Conjugation through $W$ acts on the image by the
specified $G$-action. For finite $G$, every normalized section $s$ yields
a factor cocycle $r(s(g)s(h)s(gh)^{-1})$ whose cohomology class satisfies
`Tate.IsTateClass`. In particular the class restricts to a generator of
order $|H|$ on each subgroup $H$ and the corresponding first cohomology
vanishes. This record packages the inputs of `GroupExtensionPushout` and
the subgroup conditions used in Tate–Nakayama.

Let $e:W\simeq W'$ identify the projections to $G$. Suppose a second
kernel map $r'$ satisfies $r'(e(n))=r(n)^{-1}$. Surjectivity of the
induced `kernelMap` and compatibility of conjugation give equivariance
of $r'$ (`conj_of_inverse`). For any normalized section of $W'$, pull it
back via $e^{-1}$. The factor kernel elements correspond under $e$, so
the values of the two cocycles are inverses. In additive notation the
classes are negatives, by linearity of the projection to second
cohomology (`class_of_inverse`). Each subgroup restriction commutes
with negation, and negation preserves order and generation. This gives
`tate_of_inverse` for the second map. The computation accounts for the
change from inverse reciprocity to direct reciprocity in Weil pushouts.
