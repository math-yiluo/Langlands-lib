# Building the positive-degree residual factor

`ResidualAssemblyStatement` describes how to obtain `IsResidualSlot` for
the action on the inducing representation in AGIKMS, §D.2, pp. 181–182.
It uses the full packet and the connected restriction diagram of
Remark 1.6.2, pp. 22–23, to implement the residual part of the transfer
comparison in §1.10, p. 30, and Lemma 6.3.1, pp. 106–107.

Let \(M\) be a proper Levi of the ambient index \(G\). Fix a tempered
key for its residual group of positive standard degree. Assume a
multiplicity-free full packet with signs, injective pairing and zero
Arthur element. Use `ResidualComponent` for \(s,\epsilon\). In particular
this supplies the determinant action in the even orthogonal case and
selects either the identity or the specified outer involution. Use the
restriction of the full Haar measure to the open identity subgroup.

For each full occurrence \(b\), assume its restriction is admissible
and give a finite splitting \(S_b\). Tag each summand \(k\) by a
connected model \(d\) equivalent to it, with every tag attained. Assume
the label on that model agrees with the full pairing on all connected
component representatives. Require connected strong genericity for
these models. In the outer case also require detecting tests on the full
group with the same unipotent subgroup and character. The distribution
inputs are ECR2 at strictly smaller tempered residual keys and existence
of matches by a single tensor or an allowed finite tensor sum on the
specified component.

Transport the residual group, its measure, the action of \(\epsilon\),
the unipotent datum and the representations into the designated Levi
coordinate as in the statement. Then the residual hypothesis holds for
the pullback of `ResidualMatch` with coefficients
\[
 c_d=\frac1{[G_x:G_x^\circ]}
       \sum_b \sum_{k\in S_b.I} {\bf 1}_{\mathrm{tag}(b,k)=d}.
\]
Here \(G_x\) denotes the full residual group. Its component index agrees
with the catalog index at positive degree. The formula counts the given
summands with multiplicity.

The descent of the paired action constructs a common extension for
each tag. The identity case uses the label at \(s\) directly. For the
outer case the connected labels and detected ECR2 value give the count
in `OuterGenericFiberStatement`. Translating a connected test extended
by zero puts it on the required component, so the matching hypothesis
gives a value of `ResidualMatch`. Using a tensor sum in a subsequent
character identity still requires the corresponding `TensorRelation`.
