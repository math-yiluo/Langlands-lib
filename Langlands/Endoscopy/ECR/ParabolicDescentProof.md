# Proof of tempered parabolic descent

`Langlands.Endoscopy.ECR.Parabolic.parabolicDescent` proves `ParabolicDescentStatement`. This is a conditional version of the first reduction of AGIKMS §5.2 (pp. 98–99). The idea of inducing a sum indexed by a Levi packet comes from Arthur, Proposition 2.4.3, especially (2.4.13), and Mok, Proposition 3.4.4 in v5, especially (3.4.19). The proof here compares the two sums on matching tests by ECR1 and ECR2. It requires the specific transfer and trace data of [ParabolicDescent](ParabolicDescent.md) and does not use a local intertwining relation.

## Which side contains the removed blocks

Write $P,Q$ for the residual and ambient parameters, $U=\mathrm{pad}(e)$ for the inclusion of occurrence vectors, and $B$ for the inducing multiset. `Cut.blocks` gives

$$Q_{\rm all}=B+P_{\rm all}+{}^c B^\vee.$$

Indeed, the image of the residual occurrences exhausts the good occurrences or misses two equal ones. In the second case the conjugate dual of the first missing block supplies the second one. `Cut.negative` identifies the nonzero coordinates of $Ux$ with the images of the nonzero coordinates of $x$. Coordinates outside the image vanish by the basis expansion of padding. Each tempered good block has Arthur length one, so both actual Arthur elements vanish. Thus the negative sides agree at the shifted vectors $z=x+s_P$, $y=Ux+s_Q$. Adding the two sides recovers the total multiset, and cancellation gives the positive side in `Cut.sides`.

`Diagram.identities` applies the two specified character twists. The negative twisted multiset stays fixed and the positive one acquires both $B$ and ${}^c B^\vee$, each twisted by the positive character. This is an identity of block multisets. The comparison of tests uses the diagram provided for this split.

## Transfer of the contracted test

Take $f$ supported at $Ux$. `Spectrum.support_shift` gives the same condition at $y$. The diagram supplies a matching sum of tensors $h_i$, a residual test $f_0$ equal to the contraction, and a matching sum $k_i$ for $f_0$ at $z$.

If the residual group is full even orthogonal, so is the ambient group by `Induction.index`. The retained dimensions give $\det(Ux)=\det(x)$ by `Cut.det`. At a residual point in the excluded component, $f$ therefore vanishes throughout the corresponding ambient component. `Induction.component` makes every residual term of the constant term vanish at that point. Summing and dividing preserves the vanishing. This proves `Induction.support` for either determinant parity. For a connected residual group there is no condition. Shifting again gives support at $z$.

For each linked pair $h_i,k_i$, write $d_+$ for the positive component count, $u_j\otimes v_j$ for terms of the positive constant term and $\chi_+$ for the GL evaluation twisted by $\eta_+\circ\det$. Let $V_+,V_{0,+}$ be the connected packet values. The principal tests in `Factors.Linked` and ECR1 give

$$d_+ V_+(h_i^+)=\sum_j\chi_+(u_j)V_{0,+}(v_j).$$

`TestLinearity.connected` expands each individual character of the zero-extended tests, distributes the packet weights and index, and interchanges the finite sums. Since $k_i^+=d_+^{-1}\sum_j\chi_+(u_j)v_j$ pointwise and $d_+\ne0$, the right side divided by $d_+$ is $V_{0,+}(k_i^+)$. On the negative side ECR1 identifies the two connected packet values with equal principal evaluations. Multiplying gives `Factors.value_eq`.

At tensor count one `TensorRelation.apply` reduces the two singleton sums to the usual tensor matching and ECR2. For every other count, including zero, it uses the supplied relation for the whole matching sum. Applying it in both rows and summing `Factors.value_eq` gives equality of normalized distributions

$$D_Q(y,f)=\sum_i V_Q(h_i)=\sum_i V_P(k_i)=D_P(z,f_0),$$

where $V_Q,V_P$ denote the products on the ordered factors.

## Removing the indices

Write $i_G$ and $i_{G_0}$ for the group indices and $d$ for `sheets`. `index_eq` checks the kinds using the implication from residual to ambient full even orthogonal kind. The triples $(i_G,i_{G_0},d)$ are $(1,1,1),(2,2,1),(2,1,2)$, always with $d i_{G_0}=i_G$. The same calculation applies independently on the positive side. The negative indices agree by equality of kinds. Each connected value above already includes its inverse index, so the positive division is used exactly once in the comparison of those values.

The trivial orthogonal group has index one. In particular, a connected inducing subgroup with trivial orthogonal remainder inside a full even orthogonal group gives the two-component calculation. For $O_2$ one must distinguish the subgroup used. In AGIKMS §1.2 (p. 17) and Example 4.4.1 (p. 89), $SO_2$ is a torus and its only parabolic is stable under $T$. The associated full parabolic is $O_2$ itself, with triple $(2,2,1)$. Induction from $SO_2\simeq\mathrm{GL}_1$ in the split case would instead be finite-index induction with triple $(2,1,2)$ if supplied with the indicated data. This subgroup is not a proper standard parabolic under that convention. The numerical calculation does not construct a parabolic or prove the existence of these data at any rank.

For every residual label $\pi$, `Induction.trace_contract` compares the given induction trace sum with the evaluation on the pointwise average $f_0$. Linearity and cancellation of $d\ne0$ give $\Theta_{I(\pi)}(f)=d\Theta_\pi(f_0)$. `Induction.weighted_contract` pulls this common factor outside the occurrence sum. `Spectrum.distribution_shift` identifies the residual sum with $i_{G_0}D_P(z,f_0)$, undoing both the inverse index and the Arthur shift. Consequently the induced sum is

$$d i_{G_0}D_P(z,f_0)=i_G D_Q(y,f).$$

`Diagram.compare` uses the same shift identity on the ambient side to obtain the desired unnormalized sum at $Ux$. `supported` combines this with the block and index calculations. No separation of characters or decomposition of induced packets was needed for the equality.

## The exchanged presentation and the inducing occurrence

`leviOfSupported` applies the comparison to the first reduction in AGIKMS §5.2, pp. 98–99. Exchanging back takes the residual paired multiset to the empty multiset and preserves the equality of each retained pair of labels. For a full inclusion choose $B$ to be the ambient tempered paired half. For a deletion of two equal good occurrences, add one copy of their common tempered block to $B$. The fixed-point condition in `Original` identifies its conjugate dual with the second copy. These choices give `Cut` in both cases.

The comparison on the tempered side already has the Arthur shift removed. To return it to the old packets, `Original.support` takes the dimension coordinate of the equality of realized Weil classes under exchange. Thus the determinant linear forms agree on every occurrence vector, so that the support test at the padded vector is identical on both presentations, including the nonidentity coset of a full even orthogonal group. `Transport.sum_eq` reindexes each sum by the given occurrence equivalence and uses preservation of the pairing on the common vector and preservation of the label. The residual evaluation is the formal induced character on the test and the ambient evaluation is the irreducible character there. This yields `SupportedIdentity` before using separation, multiplicity freeness, independence or determinant twists.

With those additional assumptions, `SignOccurrence.LeviPacket.ofSupported` applies. Its `unique` gives the unique inducing occurrence with nonzero coefficient, and `distinguished` gives the pairing equality there. These distinguished elements belong to the exchanged presentations, where they select even original Deligne lengths. Uniqueness among occurrences satisfying both conclusions follows already from uniqueness for the nonzero coefficient.
