# Fixed points in a filtered torsor under a finite group of invertible order

The module `Langlands.GroupTheory.FilteredTorsorFixedPoint` proves results of pure group
theory. Together they say that a finite group of order \(n\) acting on an orbit of a group
\(H\) has a fixed point when the relevant subgroups of \(H\) carry a finite filtration whose
graded pieces are commutative groups on which \(n\) is invertible. The last result takes the
derived series as the filtration, so that only solvability and an exponent condition remain as
hypotheses.

## Averaging step

`Langlands.GroupTheory.exists_mem_cocycle_correction_eq_zero`. Let \(\Gamma\) be a finite group
of order \(n\), let \(H\) be a group and let \(\theta_\gamma : H \to H\) (\(\gamma\in\Gamma\)) be
group endomorphisms that preserve a subgroup \(F \le H\). Let \(q : H \to V\) be a map to a
commutative group that is additive on \(F\): \(q(xy) = q(x) + q(y)\) for \(x, y \in F\).
Suppose that \(n n' v = v\) for every \(v \in V\), for some natural number \(n'\). Let
\(u : \Gamma \to F\) satisfy the cocycle rule
\(u_{\gamma\delta} = \theta_\gamma(u_\delta)\,u_\gamma\). Then there is \(b \in F\) with
\[
q\bigl(\theta_\gamma(b)^{-1}\,u_\gamma\,b\bigr) = 0 \qquad\text{for every } \gamma\in\Gamma .
\]

No relation between \(\theta_{\gamma\delta}\) and \(\theta_\gamma\theta_\delta\) is assumed, and
\(q\) need not be compatible with \(\theta\).

**Proof.** The map \(q\) sends \(1\) to \(0\), inverses to negatives and powers to multiples.
Let \(x_0 \in F\) be the product of the \(u_\delta\) over a list of the elements of
\(\Gamma\) (`Finset.univ.toList`). Since \(q\) is additive on \(F\) and \(\theta_\gamma\) is a
homomorphism,
\(q(x_0) = \sum_\delta q(u_\delta)\) and \(q(\theta_\gamma x_0) = \sum_\delta
q(\theta_\gamma u_\delta)\). Reindexing the first sum by \(\delta\mapsto\gamma\delta\) and
applying \(q\) to the cocycle rule gives
\[
q(x_0) = q(\theta_\gamma x_0) + n\,q(u_\gamma).
\]
Put \(b = (x_0^{-1})^{n'}\). Then \(q(b) = -n'q(x_0)\) and
\(q(\theta_\gamma b) = -n' q(\theta_\gamma x_0)\), so
\[
q\bigl(\theta_\gamma(b)^{-1}u_\gamma b\bigr)
= n'q(\theta_\gamma x_0) + q(u_\gamma) - n'q(x_0)
= q(u_\gamma) - n'n\,q(u_\gamma) = 0 .
\]

## Fixed point in a filtered orbit

`Langlands.GroupTheory.exists_fixed_of_filtration`. The data are:

- a group \(H\) acting on a set \(\Psi\) by \(\mathrm{int}\) (\(\mathrm{int}(1)\psi = \psi\),
  \(\mathrm{int}(gh) = \mathrm{int}(g)\circ\mathrm{int}(h)\));
- a finite group \(\Gamma\) of order \(n\) acting on \(\Psi\) by \(\mathrm{act}\)
  (\(\mathrm{act}(\gamma\delta) = \mathrm{act}(\gamma)\circ\mathrm{act}(\delta)\)) and group
  endomorphisms \(\theta_\gamma\) of \(H\) with
  \(\mathrm{act}(\gamma)(\mathrm{int}(h)\psi) = \mathrm{int}(\theta_\gamma h)(\mathrm{act}(\gamma)\psi)\);
- for every \(r\in\mathbb N\) and \(\psi\in\Psi\) a subgroup \(F_r(\psi)\le H\) and a map
  \(q_{r,\psi} : H \to V_{r,\psi}\) to a commutative group \(V_{r,\psi}\).

The hypotheses are:

1. \(\theta_\gamma(F_r(\psi)) \subseteq F_r(\mathrm{act}(\gamma)\psi)\);
2. \(x \in F_r(\mathrm{int}(g)\psi)\) if and only if \(g^{-1}xg \in F_r(\psi)\);
3. an element of \(F_0(\psi)\) that fixes \(\psi\) is trivial;
4. \(q_{r,\psi}\) is additive on \(F_r(\psi)\), and \(F_{r+1}(\psi)\) is the set of
   \(x \in F_r(\psi)\) with \(q_{r,\psi}(x) = 0\);
5. \(F_N(\psi_0)\) is trivial for one \(N\);
6. \(n n' v = v\) for every \(v\in V_{r,\psi}\) and all \(r,\psi\), for one natural number
   \(n'\).

If \(\psi_0\in\Psi\) and \(u^0 : \Gamma \to F_0(\psi_0)\) satisfy
\(\mathrm{act}(\gamma)\psi_0 = \mathrm{int}(u^0_\gamma)\psi_0\), then there is
\(w \in F_0(\psi_0)\) with \(\mathrm{act}(\gamma)(\mathrm{int}(w)\psi_0) = \mathrm{int}(w)\psi_0\)
for every \(\gamma\).

**Proof.** Hypothesis 4 gives \(F_r(\psi) \subseteq F_0(\psi)\), and it makes \(F_{r+1}(\psi)\)
normal in \(F_r(\psi)\): for \(g\in F_r(\psi)\) and \(y\in F_{r+1}(\psi)\),
\(q_{r,\psi}(gyg^{-1}) = q_{r,\psi}(g) + 0 - q_{r,\psi}(g) = 0\).

By induction on \(r\) the proof finds \(w\in F_0(\psi_0)\) and \(u : \Gamma\to H\) with
\(u_\gamma \in F_r(\psi)\) and \(\mathrm{act}(\gamma)\psi = \mathrm{int}(u_\gamma)\psi\), where
\(\psi = \mathrm{int}(w)\psi_0\). For \(r = 0\) take \(w = 1\) and \(u = u^0\). For the step:

- \(\theta_\gamma\) preserves \(F_r(\psi)\): by hypotheses 1 and 2,
  \(\theta_\gamma(F_r(\psi)) \subseteq F_r(\mathrm{int}(u_\gamma)\psi) = u_\gamma F_r(\psi)u_\gamma^{-1}
  = F_r(\psi)\).
- \(u\) is a cocycle: both \(u_{\gamma\delta}\) and \(\theta_\gamma(u_\delta)u_\gamma\) send
  \(\psi\) to \(\mathrm{act}(\gamma\delta)\psi\), so
  \(u_{\gamma\delta}^{-1}\theta_\gamma(u_\delta)u_\gamma \in F_0(\psi)\) fixes \(\psi\) and is
  trivial by hypothesis 3 (here \(F_0(\psi) = F_0(\psi_0)\) since \(w\in F_0(\psi_0)\)).
- The averaging step, applied to \(F = F_r(\psi)\) and \(q = q_{r,\psi}\), gives
  \(b\in F_r(\psi)\) with \(u'_\gamma = \theta_\gamma(b)^{-1}u_\gamma b \in F_{r+1}(\psi)\).
- Replace \(w\) by \(b^{-1}w\in F_0(\psi_0)\) and \(\psi\) by \(\mathrm{int}(b^{-1})\psi\). Then
  \(\mathrm{act}(\gamma)\,\mathrm{int}(b^{-1})\psi = \mathrm{int}(u'_\gamma)\,\mathrm{int}(b^{-1})\psi\),
  and \(u'_\gamma \in F_{r+1}(\mathrm{int}(b^{-1})\psi) = b^{-1}F_{r+1}(\psi)b\) by hypothesis 2
  and the normality of \(F_{r+1}(\psi)\) in \(F_r(\psi)\).

At \(r = N\) the elements \(u_\gamma\) lie in
\(F_N(\mathrm{int}(w)\psi_0) = wF_N(\psi_0)w^{-1}\), which is trivial by hypotheses 2 and 5,
so \(\mathrm{int}(w)\psi_0\) is fixed.

## The derived series of a subgroup

`Langlands.GroupTheory.subgroupDerivedSeries A r` is the \(r\)-th term of the derived series of
a subgroup \(A \le H\), taken as a subgroup of \(H\): the term \(0\) is \(A\) and the term
\(r+1\) is the commutator subgroup \([D_r, D_r]\) of the term \(D_r\). The module proves:

- `map_subgroupDerivedSeries`: \(f(D_r(A)) = D_r(f(A))\) for every homomorphism \(f\), since
  \(f[K_1, K_2] = [f K_1, f K_2]\) (`Subgroup.map_commutator`);
- `subgroupDerivedSeries_mono`: \(A \le B\) implies \(D_r(A) \le D_r(B)\);
- `subgroupDerivedSeries_succ_le` and `subgroupDerivedSeries_le_self`: the series descends from
  \(A\);
- `subgroupDerivedSeries_eq_map`: \(D_r(A)\) is the image in \(H\) of the term `derivedSeries A r`
  of the derived series of the group \(A\);
- `mem_commutator_iff_mem_commutator`: an element \(x\) of \(K\) lies in the commutator
  subgroup of the group \(K\) if and only if \(x \in [K, K]\).

## Fixed point in an orbit with solvable complements

`Langlands.GroupTheory.exists_fixed_of_isSolvable`. Keep \(H\), \(\Psi\), \(\mathrm{int}\),
\(\Gamma\), \(\mathrm{act}\) and \(\theta\) as above. Let \(U(\psi) \le H\) be subgroups with

1. \(\theta_\gamma(U(\psi)) \subseteq U(\mathrm{act}(\gamma)\psi)\);
2. \(x \in U(\mathrm{int}(g)\psi)\) if and only if \(g^{-1}xg \in U(\psi)\);
3. an element of \(U(\psi)\) that fixes \(\psi\) is trivial;
4. \(x^{n n'} = x\) for all \(x \in U(\psi)\) and all \(\psi\), for one natural number \(n'\).

If \(U(\psi_0)\) is solvable and \(\mathrm{act}(\gamma)\psi_0 = \mathrm{int}(u^0_\gamma)\psi_0\) with
\(u^0_\gamma \in U(\psi_0)\), then some \(\mathrm{int}(w)\psi_0\) with \(w \in U(\psi_0)\) is fixed
by every \(\mathrm{act}(\gamma)\).

**Proof.** Apply the previous result with \(F_r(\psi) = D_r(U(\psi))\), with
\(V_{r,\psi}\) the abelianization of the group \(F_r(\psi)\) written additively, and with
\(q_{r,\psi}(x)\) the class of \(x\) for \(x \in F_r(\psi)\) (and \(0\) otherwise). The
hypotheses of the previous result hold as follows (hypothesis 3 is condition 3 here).

- Hypothesis 1: \(\theta_\gamma(D_r(U(\psi))) = D_r(\theta_\gamma U(\psi)) \subseteq
  D_r(U(\mathrm{act}(\gamma)\psi))\).
- Hypothesis 2: \(U(\mathrm{int}(g)\psi) = gU(\psi)g^{-1}\), and conjugation by \(g\) carries
  the derived series along.
- Hypothesis 4: the kernel of the abelianization map of \(F_r(\psi)\) is its commutator
  subgroup, which is \(F_{r+1}(\psi)\).
- Hypothesis 5: by solvability, `derivedSeries (U ψ₀) N` is trivial for some \(N\).
- Hypothesis 6: it follows from condition 4 here, because every class is the class of an
  element of \(F_r(\psi) \subseteq U(\psi)\).

## Sources and use

The averaging step is the degree-one case of the fact that multiplication by the order \(n\)
of a finite group annihilates its cohomology groups (Serre, *Local Fields*, Graduate Texts in
Mathematics 67, Springer, 1979, Chapter VIII, §2, Proposition 4 and Corollary 1), made explicit
for a cocycle with values in a group that is only filtered, with the value map \(q\) in place of
a quotient map. The induction is the usual dévissage of non-abelian \(H^1\) along a central
series with uniquely \(n\)-divisible graded pieces, through the exact sequences of non-abelian
cohomology (Serre, *Galois Cohomology*, Springer, 1997, Chapter I, §5). Here the base point moves at every step, so the filtration subgroups
are only required to be normal in their predecessor, not \(\Gamma\)-stable.

In the intended application \(H = G(L)\) for a smooth affine group \(G\) over a separably
closed field \(L\) of characteristic \(p\), \(\Psi\) is the set of cocharacters of \(G\)
with conjugation as \(\mathrm{int}\), \(U(\psi)\) is the group of \(L\)-points of the unipotent
subgroup \(U_G(\psi)\), and \(\Gamma\) is a finite group of order prime to \(p\). The group
\(U_G(\psi)(L)\) is solvable and has exponent a power of \(p\), so hypothesis 4 holds for an
inverse \(n'\) of \(n\) modulo that power.
