# Tempered parabolic descent on supported tests

`Langlands.Endoscopy.ECR.Parabolic.ParabolicDescentStatement` is a conditional distributional form of the first reduction in AGIKMS §5.2. It has two parts. `SupportedStatement` compares character sums on a `Spectrum`. `LeviStatement` applies the comparison to the old packet in the sign calculation. This file states the propositions and defines their data.

## The comparison

Write $P=\phi_0$ and $Q=\phi$ for the residual and ambient tempered parameters, $B=\phi_1$ for the GL multiset and $L,M$ for the two packets. In `Cut`, $P$ has no paired part. The map $e$ from its good occurrences to those of $Q$ keeps the block labels. Either it exhausts them and $B=Q_{\rm bad}$, or it misses two distinct occurrences of a single conjugate self-dual good block $b$ and $B=Q_{\rm bad}+\{b\}$. This includes removing just the repeated pair when the paired part is empty. The last $\mathrm{SL}_2$ has dimension one on each block. Write $U=\mathrm{pad}(e)$ for extension by zero and $q$ for each component projection. For the operation $I$ of normalized induction with fixed GL factor $\tau_B$, the conclusion `Spectrum.SupportedIdentity` is

$$
 \sum_{j\in L}\langle q(x),j\rangle\,\Theta_{I(L_j)}(f)
 =\sum_{j\in M}\langle q(Ux),j\rangle\,\Theta_{M_j}(f).
$$

These are sums over occurrences. $I$ takes values in formal complex combinations of labels. The equality is required for every occurrence vector $x$ and every full test supported as in ECR2 at $Ux$. For full even orthogonal $G$, a vector of determinant parity zero requires support on $SO$, and parity one requires support on its other coset. There is no such restriction for connected groups.

`Sides` computes the negative multiset at $Ux+s_Q$ as the one at $x+s_P$. The positive side adds $B$ and its conjugate dual. The shifts here use the actual tempered parameters. `Diagrams` requires compatible data at these representatives whenever this ordered split holds. The split itself is a conclusion. `FactorIdentities` gives the resulting twisted multisets, using the same characters $\eta_+,\eta_-$ in both rows. The added multisets are each twisted by $\eta_+$. The catalog need not identify twisting the conjugate dual with taking the conjugate dual of the twist.

## Constant terms, transfer and indices

Write $i_G=[G:G^\circ]$ and $d(G,G_0)=\texttt{sheets}$ for the number of components of the inducing quotient. The geometric interpretation of the kinds, including whether the parabolic has both components, is input. The component implication in `Induction.index` excludes an index-two Levi inside a connected group, and `Factors.posIndex` does the same for the positive factor. The numerical conclusions for **each** of these two rows are

| $i_G$ | $i_{G_0}$ | $d(G,G_0)$ | $d(G,G_0)i_{G_0}$ |
|---|---|---|---|
| 1 | 1 | 1 | 1 |
| 2 | 2 | 1 | 2 |
| 2 | 1 | 2 | 2 |

A full positive-rank even orthogonal group has index two, including $O_2$. A trivial group such as $O_0$ must be represented by a connected kind, as in `Distribution`. The third row retains induction from a connected parabolic of a disconnected group, in particular the split maximal isotropic case with trivial residual orthogonal group. Its trace includes both components. The two rows can encounter this exception independently. The unchanged negative factor has equal indices by `negKind`. Rank zero for GL also makes sense in the matrix test space. There is no assertion here about which ranks or parabolics are realized by a given classical group.

The hypotheses are the following explicit test comparisons.

* `GeneralLinearData` gives tests on $\mathrm{GL}_{\dim B}(K)$, the character evaluation $\chi=\Theta_{\tau_B}$ and an identification of units. On the positive factor one uses $\chi_+(u)=\chi((\eta_+\circ\det)u)$. In an application $K=E$ and the identification implements the chosen character convention.
* `Induction.ct` supplies a finite expansion $\sum_j u_j\otimes v_j$ of the normalized constant term summed over the components. `trace` requires $\Theta_{I(\pi)}(f)=\sum_j\chi(u_j)\Theta_\pi(v_j)$ for individual labels. `component` requires the terms at a residual point to vanish if the input vanishes on the corresponding ambient component. `contract` is the function $f_0=d(G,G_0)^{-1}\sum_j\chi(u_j)v_j$. `TestLinearity` requires finite linearity of each residual character on tests, also on the residual positive factor.
* In `Diagram.transfer`, an allowed $f$ must have a transfer $\sum_i h_i^+\otimes h_i^-$ on the ordered connected factors. The contraction $f_0$ must be a test with transfer $\sum_i k_i^+\otimes k_i^-$. Both use the embedding specified by their `Endoscopic` data. `TensorRelation` uses `ECR2Statement` at size one. At every other size used it requires ECR2 for the entire matching sum. This extension is additional to a literal pure-tensor reading of §1.6. No individual tensor in a sum has to match $f$ separately.
* For each $i$, write $\sum_j u'_j\otimes v'_j$ for `Factors.ct` on $h_i^+$ and $d_+=d(G_+,G_{0,+})$. `Linked` requires $k_i^+=d_+^{-1}\sum_j\chi_+(u'_j)v'_j$ pointwise. It requires matching principal twisted GL tests $b,c_j$ for $h_i^+,v'_j$ with Whittaker extension evaluations satisfying $d_+\widetilde\Theta_+(b)=\sum_j\chi_+(u'_j)\widetilde\Theta_{0,+}(c_j)$. Thus the GL evaluation uses the **average** of the component sum. For $h_i^-,k_i^-$ require matching principal tests with equal extension evaluations. `Stable` supplies ECR1 for each of these four principal data. The connected packet values in ECR1 already contain their individual inverse indices. The existence of the indicated principal preimages is a hypothesis on the selected tests only.

These conditions retain the compatibility of transfer with constant terms after GL evaluation, and the GL trace calculation with its normalization. Their intended interpretation uses right translation, normalized induction with $\delta_P^{1/2}$, the pinned Whittaker normalization, self-dual root measures and compatible quotient measures. Construction of these data, proof of the trace formulas and realization of the catalog, tests, irreducible characters and packet assignments for actual groups are outside the statement. In particular it does not infer these properties from Hypothesis 5.1.1 alone.

## Application to the sign

`SignOccurrence` stores the **exchanged** parameter. `Exchange` compares blocks by `swapClass` on the Weil realizations, with the Deligne factor first and Arthur factor last. `Original` supplies admissibility, good types, duality and tempered lengths after exchanging back. `Transport` identifies packet occurrences bijectively, preserving labels and pairings on common occurrence coordinates. The application uses the `QuadraticWeilLift` scope of `SignOccurrence`. The first part of the statement has no quadratic extension hypothesis.

For each `LeviDeletion` the second part asserts existence of a suitable $B$ and works for any such cut. The supported equality is obtained on the transported packets before imposing any character independence. Given injectivity of the smaller pairing, distinct ambient labels, independence of the ambient full characters and, for full even orthogonal targets, `TwistComparison`, this equality feeds `SignOccurrence.LeviPacket.ofSupported`. The twist data include component restrictions and trace additivity, determinant actions on both packets and commutation with induction. The result gives a unique inducing occurrence with the distinguished pairing equality. Here the distinguished classes are those of the **exchanged** parameters, selecting even original Deligne lengths. The statement does not establish semisimplicity, interpret nonzero coefficients as embeddings, or calculate the rank change.

## Origin

This is a derived route to the distributional step. Arthur and Mok form the Levi sum and induce it, then use the local intertwining relation to finish the character comparison. Here ECR and the explicit matching diagram replace that final argument. Arthur's outer orbits and symmetric tests do not by themselves give the full orthogonal comparison used here.

* Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §§1.2 and 1.5–1.6, pp. 16–17 and 19–22, Hypothesis 5.1.1 and first reduction of §5.2, pp. 97–99.
* Arthur, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, Proposition 2.4.3, pp. 102–105, especially (2.4.12)–(2.4.13) and (2.4.16)–(2.4.17).
* Mok, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, Proposition 3.4.4, pp. 74–76, especially (3.4.18)–(3.4.19) and (3.4.23)–(3.4.26). The number used in AGIKMS §5.2 agrees with the arXiv v5 proposition number. The page references are to v5.
