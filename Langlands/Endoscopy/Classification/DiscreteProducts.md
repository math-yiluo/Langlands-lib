# One comparison for the full family of local Fourier labels

`DiscreteSamples.OrdinaryProducts` formulates a sufficient hypothesis for the discrete packet construction. It combines the product tests in `DiscreteSelection` with the ordinary local packet factors in `SupplementaryPackets`. The model is the choice of supplementary members and the Fourier comparison in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.12)–(7.4.16), pp. 421–424.

Fix global lifts and supplementary places `T`. Write $G$ for the full global component quotient, $q$ for localization at the distinguished place, $z$ for the global Arthur class, $d$ for the orbit count and $a_y$ for a chosen block representative of $y\in G$. The input `global` is one identity for all test triples $f,t,w$.

$$
d\sum_{y\in G}\epsilon(z+y)\,g_y(f)\,U_{q(z+y)}(t)
  \prod_v P_v(a_y,w_v)
= |G|\sum_k n_k\,\Theta_{\pi_k}(f)\,\Theta_{u_k}(t)
  \prod_v\Theta_{A_k(v)}(w_v).
$$

Here $g_y$ evaluates the distinguished GL expression at $q(y)$, $U$ is the auxiliary family and $P_v$ is `packetFactor`, the indexed packet distribution at the replicated representative. `rowTrace` multiplies the ordinary supplementary irreducible traces on the right. The test spaces, the rows with their natural weights and all these functions are fixed before choosing a character.

`comparison` applies `prescribe` to the character $y\mapsto\epsilon(-y)\chi(-q(y))$ using multiplicity freedom and surjectivity of the supplementary pairings. For the resulting tuple, `supplement_value` and the section equation identify the product on the left with the supplementary family evaluated at $z+y$. This gives `ProductComparison χ`. In the even orthogonal case with all block degrees even, `flip` supplies an index-two reflection on the retained rows for each tuple, so it applies in particular to the one just selected.

With the zero rows, principal kernel hypothesis and ECR1 in strictly smaller degrees, `isolation` and `first` apply `fromProducts` and `first_fromProducts` to obtain Fourier isolation and ECR1 for the resulting packet. The global identity, arithmetic assembly, local hypotheses and reflection data remain inputs. Identification with a preassigned table packet requires a separate argument.
