# Realizing the unitary parameter

This is the p-adic unitary case of the parameter construction used in the scalar comparison of AGIKMS, Appendix A.6, Lemma A.6.1.

Let $w$ be the chosen lift of $-1$. Its inverse has the same reciprocity value. Apply `unitaryStandardTorus` there, using the given outside lift $s$. This gives a torus $T$ and the action on the inducing representation for all split central cocharacters evaluated at $-1$. The inverse occurs because the Artin pair is dual to the geometric pair. The splitting hypothesis rules out the split constructor, and identifies the kernel of the sign character with the subgroup for the given quadratic field.

Every returning weight belongs to the initial positive set. By `unitaryCorootLabels` such a weight is a nonzero restricted coroot $\theta-\theta'$ with $\theta$ the restriction of a coordinate of a general linear block. To identify the opposite pair, apply `unitaryBlockDuality`. When $\theta'=-\theta$, the general linear clause of the tempered Levi parameter identifies the parameter at that negative coordinate with the conjugate dual for $s$, exactly as required.

The same labels give the diagonal for the prescribed pair. In the opposite-coordinate case apply `unitaryAsaiDiagonal` to the signed Asai identification. Otherwise apply `unitaryMixedDiagonal` to the induced mixed identification. Both give a marking of the absolute coroots and diagonal entries equal to $T$ on each coroot times the corresponding diagram sign at $w$.

Apply `quadraticRootBasis` with this marking to obtain a continuous pinned representation and the Levi diagonal comparison at each returning weight. Elsewhere there is only a continuity requirement on the pinned representation, met by the underlying Weil representation of the given pair. Choosing these representations constructs `PadicClassical.Parameter` with the prescribed splitting and pair family, and with the very same $T$ that gives the central action.
