# The packet hypotheses and the two standard planes

`localBoundary` proves [LocalBoundaryStatement](LocalBoundary.md) for a single [local packet assignment](LocalSystem.md). It specializes the induction hypotheses of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Hypothesis 1.10.4 on pp. 32–33 and Hypothesis 5.1.1 on p. 97. The two examples use the parameter and character conventions of §§1.5–1.6, pp. 19–23, and the factor interchange and intertwining relations of §1.10, pp. 29–33. The source is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Passing from occurrences to a subset

`PacketTable.subset_iff` identifies `TemperedSubset` with injectivity of the occurrence labels and temperedness of every label. In the forward direction, two equal labels define the same point of the image. Injectivity of the map into the image then identifies the two occurrences. Each label is tempered by membership in the image.

Conversely, the map from occurrences onto their image is surjective by construction. Injectivity makes it an equivalence $e$. Assign to a point $c$ of the image the pairing at $e^{-1}(c)$. Pulling back along $e$ recovers the original pairing on each occurrence. The temperedness of each image point follows by choosing an occurrence mapping to it.

## The two ranges of standard degrees

In `LocalSystem.boundary` the two formulations of Hypothesis 1.10.4 agree by definition. Applying `subset_iff` at each tempered parameter in range gives the equivalence for Hypothesis 5.1.1.

Now assume `Below` and `Early` at $G$. If $H$ has the same standard degree as $G$, every index below $H$ lies below $G$. The restricted comparison and then the tempered stage therefore hold at **every** such $H$. At $G$ this gives the first clause of Hypothesis 1.10.4. The conclusion at each strictly smaller index gives relations for all its parameters, proving the second clause. By [standardDescent](StandardDescentProof.md), every proper Levi residual index lies in this smaller range.

For Hypothesis 5.1.1, take the tempered stage from the smaller conclusion in the strict case and from `Early` in the equality case. Retain the character relations, injectivity and temperedness. This obtains the inputs to the co-tempered step without invoking that step.

## Two parameters for $\mathrm{SO}_3$

The [Deligne plane](LocalPlane.md) acts trivially on the Arthur factor, so it is tempered. Interchanging the two factors gives the co-tempered Arthur plane. If the latter class had a tempered representative, evaluate the conjugacy equation on the Arthur factor at
$u=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$.
The equation becomes $g=u g$ with $g$ invertible. Cancellation would force $u=1$, contradicting the upper-right entry.

At split $\mathrm O_2$, Hypothesis 5.1.1 reaches the Deligne plane for $\mathrm{SO}_3$ because both groups have standard degree two. This gives the tempered subset and both character identities. Each good block occurs in the expanded multiset, so `presents` forces its Arthur dimension to be one. Thus the sum defining $s_\psi$ has no terms. In (ECR1) every weight is one and the group index is one. For every matching principal pair, `planeCharacter` gives

$$\Theta_{\widetilde\pi_\psi}(\widetilde f)=\sum_j\Theta_{\pi_j}(h).$$

At split $\mathrm O_4$, `LeviPackets` applied to `splitFourLevi` gives the relations for every parameter of the residual $\mathrm O_2$. The strict inequality $2<4$ also gives the relations for the Arthur plane of $\mathrm{SO}_3$. For the residual group, `support_shift` preserves the permitted component when $s$ is replaced by $s+s_\psi$. Apply (ECR2) to the ordered matching pair for this shifted representative. By `distribution_shift`, the two copies of $s_\psi$ cancel in the weight and multiplication by the index removes the normalization. For the full orthogonal plane that index is two, so `orthogonalPlane` gives

$$2 f'_{\mathrm O_2}(\psi,s+s_\psi)=\sum_j\langle s,\pi_j\rangle_\psi\,\Theta_{\pi_j}(f).$$

Both sums run over occurrences. Finally, given **all nine** steps, `planeCases` applies [stagedInduction](StagedInduction.md) with `standardDescent` at $\mathrm{SO}_3$. The co-tempered stage supplies `Scalar` for the Arthur plane and the co-tempered relations supply `ALIR`. The proof specializes the plane results to `localWeilGroup F` for each `PadicField F`. The packet assignment, comparisons and indicated induction steps remain inputs.
