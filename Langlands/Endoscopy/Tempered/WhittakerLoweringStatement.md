# The Whittaker vector and linked root maps

`Langlands.Endoscopy.Tempered.WhittakerLoweringStatement` gives the
geometric coefficient calculation in the proof of AGIKMS, Lemma D.3.1,
and compares it with the normalization of `Weighted.KostantRootMaps`.
The group is split connected reductive over a field of characteristic
zero, with pinned simple vectors $X_a$. Assume that $\beta$ is a bilinear
form satisfying $\beta([h,x],y)=\beta(h,[x,y])$. Suppose $Y$ lies in
the sum of the opposite simple root spaces and satisfies the unit
Whittaker condition $\beta(X_a,Y)=1$ at each simple root. These are
conditions on Lie algebra vectors. No exponential map is used.

There exist opposite vectors $y_a$ with $[X_a,y_a]=d a^\vee(1)$.
For these choices $b_a=\beta(X_a,y_a)$ is nonzero and

$$
Y=\sum_a b_a^{-1}y_a.
$$

Let $c$ be any simple coroot expansion of the sum of positive coroots.
For a pinning with raising vectors $c_a b_a X_a$, linked root maps for
this expansion exist. Every such family has positive and negative
tangents $b_a X_a$ and $b_a^{-1}y_a$, respectively. Thus the positive
root maps used in the Weyl lifts have the scaling $b_a$ that appears
in the change of splitting in Appendix D.3. This calculation does not
evaluate a transfer factor.
