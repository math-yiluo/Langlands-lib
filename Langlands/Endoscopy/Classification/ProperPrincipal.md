# Principal transfer for a common marked packet

This is a conditional descent argument for (ECR1) in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.6, motivated by induction from a proper Levi in §1.10. Write $x$ for the upper key, $y$ for the residual key of a proper induction, and $\iota$ for extension by zero along the retained indices. Fix the parabolic model and an `OriginChart` $C$. The ambient group is nonarchimedean and second countable. The GL blocks are second countable.

## Character descent

`fullResidual` evaluates the ordinary constant term in the GL product variable by the actual inducing character $\theta$. On even orthogonal groups `supported` uses determinant compatibility under $\iota$ and the chart's component condition to preserve the required support at $s$ for tests supported at $\iota s$. It uses both implications of the component condition to cover both cosets.

Assume also second countability of the residual group and the ordinary induction trace statement. For an admissible induced representation `trace_full` combines that statement with tensor character descent. For a component action, the central quotient identifies $\iota s+s_{\psi_x}$ with $\iota(s+s_{\psi_y})$. Hence on each occurrence the action is scalar with exactly the shifted residual sign. Applying `trace_full` term by term proves `action_pad`. Given a common `ProperModel` with packet $Q$, choose its marking at this positive presentation. Reindexing its occurrences and applying the marking's trace identity gives `ProperModel.padded`,

$$
  D_{Q}(\iota s,f) = D_{\Pi_y}(s,C.\mathrm{fullResidual}(f)).
$$

This equality holds on all tests. The trace calculation uses just the induced representations coming from residual packet occurrences. It needs no character expansion matrix on all residual classes.

## Principal matches

Assume the two principal GL groups are second countable. `PrincipalRows` requires a `PrincipalData.Cycle` for the fixed inducing representation. For each upper principal match $b,h$ one must supply an expansion $E$ of the twisted constant term of $b$ and distributions $O_j$ detecting $\theta$. Every evaluation of the contracted test by $O_j$ must match the corresponding `slice` of $h$ at $y$. The family may depend on $b,h$ and uses one common expansion for those tests. Connected support of the slice follows from the component law.

Under the twisted induction trace statement and lower (ECR1), `PrincipalRows.residual` first compares $O_j\otimes U$ on the contracted test with $O_j\otimes V$ on the ordinary constant term of $h$, where $U$ is the lower extended character and $V$ is the residual packet distribution at zero. By tensor Fubini, all the $O_j$ annihilate the difference after pairing with $U,V$. Detection gives equality for $\theta$. The cycle trace with scalar one gives the upper extended character, and Fubini on the other side gives $V(C.\mathrm{fullResidual}(h))$. Finally `ProperModel.principal` uses `padded` at zero to deduce (ECR1) for $Q$. The matching of slices and the cycle are inputs. No ordered transfer comparison at $x$ enters this proof.
