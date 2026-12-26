# Integral nilpotent weights and the tangent space to the orbit

The theorem `splitNilWeights` proves `SplitNilWeightsStatement` for
the two split families `Family.sp` and `Family.oddSO`. Write \(V=F^N\)
for the defining representation, \(B\) for `gram b n F` and \(L\) for
`modelLattice b n F`. Three results are combined:

* `Generic.skewGrading` (module `Langlands.Endoscopy.Generic.SkewGradingProof`,
  proving `Generic.SkewGradingStatement`): a grading of \(V\) adapted to
  the nilpotent, with lifts of positive homogeneous skew matrices;
* `Tempered.gradedAxes` (module `Langlands.Endoscopy.Tempered.GradedAxesProof`,
  proving `Tempered.GradedAxesStatement`): one element of a subgroup
  that reduces isotropic lines straightens every step of a self-dual
  filtration;
* `Tempered.skewImage` (module `Langlands.Endoscopy.Tempered.SkewImageProof`,
  proving `Tempered.SkewImageStatement`): the commutator criterion.

## The grading of the nilpotent

The Gram matrix \(B\) is a unit, by `coe_gramUnit` and `gramUnit`. By
`gram_swap` it is symmetric for `oddSO` and skew-symmetric for `sp`
(lemma `symmetry`). Let \(x\in\mathfrak g\) be nilpotent, so
\(x^tB+Bx=0\). Then `Generic.skewGrading` gives a skew matrix \(h\)
whose integer eigenspaces \(W_i=\ker(h-i)\) span \(V\) and are
independent, with

* \(xW_i\subseteq W_{i+2}\),
* \(u^tBv=0\) for \(u\in W_i\), \(v\in W_j\) and \(i+j\neq0\),
* for \(a>0\), every skew \(t\) with \(ht-th=at\) is \(xy-yx\) for a
  skew \(y\).

## The integral flag argument

Let \(K\) be the subgroup `stabilizer b n F` of `points b n F`: the
elements \(k\) such that \(kv\in L\iff v\in L\) for all \(v\). The
hypotheses of `gradedAxes` for the coordinates `coordinates b n F`,
which have the \(n\) outer hyperbolic pairs, are checked as follows.

* Line reduction (`reduce`). Let \(i<n\) and let \(z\neq0\) be isotropic
  with \(z_j=z_{j^{\mathrm{rev}}}=0\) for \(j<i\). By `exists_carries`
  some isometry carries \(z\) to a multiple of \(e_i\). By
  `exists_mem_points` it can be taken in `points b n F`, preserving
  \(L\) in both directions and fixing \(e_j\) for \(j<i\). Such an
  element lies in \(K\) and in `initialFlag` of level \(i\) (lemma
  `mem_initialFlag_iff`), and the coordinates of its image of \(z\)
  beyond \(i\) vanish.
* Nondegeneracy (`nonsingular`). Pairing a vector with
  \(e_{j^{\mathrm{rev}}}\) gives a unit times its \(j\)-th coordinate,
  by `form_single_right`.
* Anisotropic middle (`middle`). By `exists_ne_rev`, a nonzero isotropic
  vector has a nonzero coordinate \(a\) with \(a\neq a^{\mathrm{rev}}\),
  so some coordinate in a hyperbolic pair is nonzero.

The third property of the grading says that \(B\) pairs only opposite
weights. Thus `gradedAxes` applies to \((W_i)\) and gives \(k\in K\) and
integers \(d_j\) with \(d_{j^{\mathrm{rev}}}=-d_j\) and
\[
 v\in V_{\ge a}:=\sum_{i\ge a}W_i
 \quad\Longleftrightarrow\quad
 (kv)_j=0\ \text{whenever }d_j<a
\]
for every integer \(a\); here \(V_{\ge a}\) is `gradeAtLeast W a`. The
element \(k\) of `points b n F` preserves \(L\) in both directions.

## The weights of the nilpotent

The lemma `raises` gives the second condition. Fix \(j\). The displayed
criterion with \(a=d_j\) gives \(k^{-1}e_j\in V_{\ge d_j}\). Induction
over the supremum defining \(V_{\ge d_j}\), using \(xW_i\subseteq
W_{i+2}\subseteq V_{\ge d_j+2}\) for \(i\ge d_j\), shows
\(xk^{-1}e_j\in V_{\ge d_j+2}\). By the criterion with \(a=d_j+2\), the
\(i\)-th coordinate of \(kxk^{-1}e_j\) vanishes when \(d_i<d_j+2\). So
\((kxk^{-1})_{ij}\neq0\) implies \(d_j+2\le d_i\). The matrix
\(kxk^{-1}\) is `k • x` for `adjointAction b n F`.

## The commutator criterion

Let \(z\in\mathfrak g\) with \((kzk^{-1})_{ij}\neq0\Rightarrow d_j<d_i\).
The lemma `orthogonal` verifies the hypothesis of `skewImage`. Take
\(v\in W_j\), so \((kv)_t=0\) whenever \(d_t<j\). Then for \(d_a<j+1\)
\[
 (kzv)_a=\sum_t (kzk^{-1})_{at}(kv)_t=0,
\]
since a nonzero entry \((kzk^{-1})_{at}\) forces \(d_t<d_a\le j\) and
hence \((kv)_t=0\). By the criterion, \(zv\in V_{\ge j+1}\). If
\(u\in W_i\) and \(i+j\ge0\), each summand \(W_c\) with \(c\ge j+1\)
satisfies \(i+c\ge1\), so it is orthogonal to \(u\); by induction over
the supremum, \(u^tB(zv)=0\).

Now `skewImage`, applied to \(B\), \(x\), \(h\) and the lifts of
positive homogeneous skew matrices from `Generic.skewGrading`, gives a
skew \(y_0\) with \(xy_0-y_0x=z\). With \(y=-y_0\) this reads
\(z=yx-xy\), the order of the derivative of conjugation in the
statement.
