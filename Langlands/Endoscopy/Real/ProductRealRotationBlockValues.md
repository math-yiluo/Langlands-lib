# A two-block expansion of the weighted character

Fix $s.\mathrm{NO}=2(m+1)$, a chamber $C$ of weights $k$, a move $a$ of flip product $d$, and signs $u$ on the weight planes. For each assignment $v\in\mathrm{RotationSigns}(u)$ take any permutation $p_v$ with $v\circ p_v=u$ in chamber order. Such permutations exist by [the block numerator calculation](ProductRealRotationBlocks.md). With reference signs $z$ and a marking $r\in\mathrm{RotationSigns}(z)$, define `blockScalar` and `Chamber.blockValue` by

$$
 B_{u,v}(r,t)=\frac{\langle r,v\rangle}{\langle z,u\rangle}
 \frac{S(u)}{X(v,t)},\qquad
 V_{u,p_v}(t)=Q_d(u,k,t\circ p_v).
$$

Here $\langle\cdot,\cdot\rangle$ is `signLabel`. The shuffle sign $S$, mixed trace product $X$ and sum of products of parity quotients $Q$ use the [denominator conventions](ProductRealRotationCross.md) with signs reindexed in chamber order. The scalar is defined for arbitrary sign lists $u,v$ even without a matching permutation.

## Dependence on the choices

Reindex both subtype products along $p_v$ to get $X(u,t\circ p_v)=X(v,t)$. Thus `Chamber.signFibre_quotient` identifies $S(u)V_{u,p_v}(t)/X(v,t)$ with the sign fibre divided by the full denominator $D(t)$. Since $S(u)^2=1$ and $X(v,t)\ne0$ if $D(t)\ne0$, cancellation gives `Chamber.blockValue_eq`, independence of $p_v$ on this locus. There `blockScalar_ne_zero` also follows. With $[v]$ denoting the class modulo diagonal signs, `blockScalar_marking` gives

$$
 B_{u,v}(r,t)=\lambda_r([v]) B_{u,v}(z,t)
$$

by multiplicativity of the [relative sign pairing](ProductRealRotationPairing.md). Dividing the marked block numerator termwise and using the formula for the mixed product gives `Chamber.markedQuotient_blocks`.

## Character and section formulas

Assume `R.IsConnectedRealPoints`, a compact Cartan with `PreconnectedSpace`, a positive system $P$, independent frame forms, a Haar measure on `R.zeroGroup`, a [rotation model](ProductRealRotationModel.md) and a complex chart over the real chart. Suppose an orthogonal section matches a discrete real sum and the chamber exponent at $a$ belongs to `OrientedSpectrum`. Put $q=$ `identityComponentCartanNumeratorSign P P hc`. Weight the oriented class with [spectral signs](ProductRealRotationSpectrum.md) $y$ by $\lambda_y([u])$.

At torus coordinates $t$ with $D(t)\ne0$, on any Cartan lift of a rotation marked by $r$, `Frame.weightedCharacter_blocks` evaluates this weighted character as

$$
 q\sum_{v\in\mathrm{RotationSigns}(u)} B_{u,v}(r,t)V_{u,p_v}(t).
$$

This is substitution in [the marked character formula](ProductRealRotationAlternant.md). For `StrongRotation` coordinates and any section, `Frame.RotationSection.transform_blocks` gives its transform at $w$ as

$$
 q\sum_{v\in\mathrm{RotationSigns}(u)}
 \left(\sum_{r\in\mathrm{RotationSigns}(z)}\lambda_r(w[v])\right)
 B_{u,v}(z,t)V_{u,p_v}(t).
$$

Apply the marked section formula, interchange finite sums and use `blockScalar_marking`. The inner sum is over the signature of $z$, whereas the outer sum uses the signature of $u$. The calculation does not identify the scalar with a Whittaker-normalized transfer factor, the two parity quotients with characters of specified smaller groups, or the oriented family with a normalized packet.
