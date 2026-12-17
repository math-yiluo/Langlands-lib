# Convergence of continuous terms with an intertwining operator

`kpIntertwinedWordTrace A B Y l` is the trace of $B Y_l A$, with $Y_l$ the ordered product of the operators for the letters of the word $l$. Here $A$ models the test before insertion of the unramified operators and $B$ can include an intertwiner. This is an internal calculation for the integral terms of `KPMixedBlockIdentity`.

Suppose $BA$ is trace class and each $Y_a$ acts by a scalar $z_a$ on the range of $A$. Induction on $l$ gives $Y_l A=(\prod_{a\in l}z_a) A$. Applying trace homogeneity yields

$$
 \operatorname{tr}(B Y_l A)=\operatorname{tr}(BA)\prod_{a\in l}z_a.
$$

If $\operatorname{tr}(BA)\ne 0$, some $Ax$ is nonzero. Applying the operator norm inequality to that vector bounds $|z_a|$ by $\|Y_a\|$. There is no commuting assumption on $A$ or $B$.

`KPDiffuseWordExpansion.of_supported_bounds` allows the estimates on the standard Hecke scalars in `of_rotating_series` to hold almost everywhere on the nonzero locus of the density. Where a measurable representative of the density vanishes, replace the Satake family by the constant multiset of ones. This preserves measurability of the scalar coordinates, gives uniform bounds everywhere up to null sets, and preserves both the rotating root condition and the weighted integrals.

`of_operator_series` applies these facts to the sum over a countable family of Haar integrals of $\operatorname{tr}(B Y_l A)$. Hilbert spaces and operators may vary with both the summand and the spectral variable. Assume the trace class condition and scalar action almost everywhere, with scalars given by `heckeLetters` and the standard scalars almost everywhere strongly measurable. Assume uniform essential operator norm bounds per unconjugated generator and a rotating Satake root in each summand at a common good place wherever the empty-word density contributes. Integrability of each empty-word trace and summability of its $L^1$ norms then suffice for the diffuse expansion. Absolute convergence for the words follows in `of_rotating_series` by bounding each letter on the support. This leaves the actual spectral formula and the estimates for the empty word as inputs.
