# Simple projection using joint archimedean orbital rows

Arthur, *The Endoscopic Classification of Representations*, §2.1,
Proposition 2.1.1 and Corollary 2.1.2, pp. 61–62, and §3.4, (3.4.11),
pp. 150–151, treat the local and global images of transfer. The simple
member is prescribed in §3.5, Corollary 3.5.3, p. 163. For unitary groups
see Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv v5, §3.1, Proposition 3.1.1(b), (3.1.9), p. 44,
and §4.3, pp. 95, 99–100. The trace models and compact types follow
the framework of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, IV.1.3–4, (1), pp. 429–433, and IV.3.3–5,
pp. 460–464.

`SimpleJointStatement` is a sufficient criterion for simple projection.
It uses the results collected in `SimpleJointLemmas`. Take an admissible
Hecke comparison with symmetric transfers, connected reductive source,
trivial central subgroups on the source and selected simple target, and
a realization of their regular rows by matching blocks. Assume the
finite-place descriptions `ClassicalAt` of `SimpleSections`.

At infinity `JointData` requires maximal compact subgroups and the
following data for the whole archimedean product.

* `JointGeometry` gives the transferred orbital rows \(T\) and stable
  orbital rows \(S\) on all smooth compactly supported tests. They
  agree with the given block rows on slices and satisfy forward
  geometric matching, \(\operatorname{im} T\subseteq\operatorname{im} S\).
  The stable test quotient is taken by \(\ker S\).
* For twists induced by the adelic ones, `JointCharacters` requires the
  ordinary and stable trace models and stable coordinates `StableRows`
  of `SimpleTrace`. The Weyl action is pullback by the inverse permutation
  of ordinary parameters. The selected inducing charts are closed under
  these permutations. For two selected parameters in the same orbit,
  the stable rows correspond by precomposition on tests with a map
  changing each point by finitely many prescribed single-place
  automorphisms. The empty sequence is allowed.
* The normalization for matching pairs \(Tf=Sg\) is
  \[
    \Psi([g])(j,z)=\Phi(f)(\iota(j),z).
  \]
  Here the transforms are read in the stable and ordinary coordinates,
  respectively. The identity and the Weyl and covariance rules are
  inputs for the chosen data.

The conclusion is reverse lifting on the selected global member,
surjectivity of its projection and `LinearSection`. For a prescribed
representative the selected family component equals it exactly. The
source vanishes precisely when the prescribed stable image vanishes.
At every other component the representative vanishes precisely when
the transferred image there vanishes. For any spectral side whose
family and member spaces are identified by equivalences intertwining
the projection, `Embeds` follows.
