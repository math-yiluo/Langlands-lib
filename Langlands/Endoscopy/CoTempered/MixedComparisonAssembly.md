# The mixed comparison of Lemma 4.4.4 from its inputs

The module states how all the data of a comparison `MixedPairing.Comparison D y x` arise together from the inputs of the proof of Lemma 4.4.4 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, printed pp. 89–91. As in `MixedComparisonStatement`, the key $y$ plays the role of $\psi$ and $x$ that of its Aubert dual $\widehat\psi$; in the inductive case (c) of §7.6 the lemma is applied through Corollary 4.5.3 to the parameter $\widehat{\psi'}$, so there $y$ is the hatted key. The statement combines three Library statements:

- `MixedFactorComparisonStatement` (Lemma 4.4.4 (1) for the positive factors $\psi_+$ at every $s$);
- the co-tempered negative factor comparisons `PacketTable.Transfers.Negative.factor` of `Classification/LocalAubertNegative`, for the negative factors $\psi_-$;
- `MixedComparisonStatement` (the chain in the proof of Lemma 4.4.4 (2)), which turns factor comparisons into the twist comparison and the commutation clause.

## The statement

`MixedComparisonAssemblyStatement` takes a packet table with transfers `D`, infinitesimal data `R`, a duality `J : B.Duality`, keys $y, x$, an equality `hg` of the groups of $x$ and $y$, an additive isomorphism `move` of the groups of component representatives (in the application $e(\rho,a,b)\mapsto e(\rho,b,a)$), and an equivalence `dual` of irreducibles agreeing with `J.dual` (as a heterogeneous equality). Its hypotheses fall into three groups.

Hypotheses on the whole pair:

- for a full even orthogonal group: component tests at $x$, determinant twists on both groups acting on the two packets, with `dual` carrying one twist to the other and the signs of `J` invariant under the twist;
- every supported test at $(x,\mathrm{move}\,s)$ is a sum of supported tests with pure matching pairs;
- a supported test with a matching pair at $(x,\mathrm{move}\,s)$ is supported at $(y,s)$, with a matching pair at $(y,s)$ whose two connected tests are the same;
- `D.EndoscopicAubert y J s` for every $s$ (Hiraga, *On functoriality of Zelevinski involutions*, Compos. Math. 140 (2004), Theorem 1.5; Xu, *On Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N) and SO(N)*, Canad. J. Math. 69 (2017), (A.1));
- ECR2 at $y$;
- on supported tests of every component at $y$, the virtual character of `J` is $\beta(\pi)\,\Theta_{\hat\pi}$ (Theorem B.2.3).

Hypotheses on the positive factors, for every $s$, with $y_+$ the positive key `(D.choice y s).pos.key` and $x_+$ the positive key `(D.choice x (move s)).pos.key`:

- an equality `hp s` of the positive factor groups at $(x,\mathrm{move}\,s)$ and $(y,s)$, and an equivalence `pdual s` of their irreducibles agreeing with `J.dual`;
- a scalar `β s` (the scalar $\beta(\psi_+)$) with square one, and the squares of the signs of `J` on the positive factor group equal to one;
- a twisted distribution `T s` on the twisted coset of $y_+$;
- ECR1 at $y_+$ and at $x_+$;
- `D.PrincipalAubert` at $y_+$ for the twisted GL character and `T s`;
- every connected test of the positive factor group of $x$, moved along `hp s` to $y_+$, is matched by a twisted test of $y_+$;
- every such matching pair $(f,t)$ at $y_+$ gives a matching pair $(f',t)$ at $x_+$ with $T_s(f)=\beta_s\,\Theta_{\tilde\pi_{x_+}}(f')$, the twisted GL character of $x_+$;
- on connected tests at $y_+$, the virtual character of `J` at the identity component is $\beta(\pi)\,\Theta_{\hat\pi}$.

At $s=0$ the positive factor is the whole parameter, so the hypotheses of this group at $s=0$ concern the whole parameters of $y$ and $x$; Lemma 4.4.4 itself assumes Hypothesis 4.4.2 for both $\psi$ and $\widehat\psi$.

Hypotheses on the negative factors:

- a family `N : ∀ s, PacketTable.Transfers.Negative D R J y x s (move s)`, a co-tempered negative factor at every $s$;
- on connected tests at the negative key `(D.choice y s).neg.key`, the virtual character of `J` at the identity component is $\beta(\pi)\,\Theta_{\hat\pi}$.

The conclusion is that there are positive factor comparisons `pos s` whose duality is `pdual s`, whose signs are those of `J` and whose scalar is `β s`, that for a full even orthogonal group there is a twist comparison `B.S.TwistComparison (B.packet y) (B.packet x) (MixedPairing.image dual (J.sign _))`, and that `MixedComparison.Commutes D move dual (J.sign _) pos (fun s => (N s).factor)` holds.

The facts about the negative factors that `MixedComparisonStatement` needs (equality of the negative factor groups, agreement of the dualities and signs of `(N s).factor` with those of `J`) follow from the fields of `N s` and are not hypotheses.

## Building the comparison

Given in addition the determinant condition `det : ∀ s, (B.P x).family.det (move s) = (B.P y).family.det s` and the squares of the signs of `J` at the group of $y$, the conclusion yields the comparison
`MixedComparison.comparison hg move det dual (J.sign _) sign_sq twists pos (fun s => (N s).factor) commute`,
where `twists` is chosen from the nonempty twist comparison. Its fields are the given data by definition; in particular its negative factor comparison at $s$ is `(N s).factor`, the form required by `PacketTable.Transfers.Negative.neg_zero` and `PacketTable.Transfers.Negative.neg_singleton`.

This file states the result and does not prove it.
