# Local splittings for finite central extensions

`Langlands.Covering.KaplanSzpruch.LocalSplittingsStatement` states a neighborhood version of Kaplan–Szpruch §2 for the actual rational points of a connected reductive group scheme over any nonarchimedean local field. The topology is `rationalPointTopology`. The covering group is a Hausdorff topological group. The projection is a continuous open surjective homomorphism with finite central kernel. The kernel itself plays the role of the finite abelian coefficient group.

## Topology and lifts

`LocalCoverProperties` concludes that the projection is a `RealReductive.IsFiniteCentralCover` (a general topological group predicate despite its namespace), a covering map and a proper map. The covering group is locally profinite. `IsLift` means a continuous homomorphism from a subgroup to the covering group whose projection is the inclusion. Each lift is a topological embedding, open when its domain is open in the base. Every identity neighborhood contains a compact open subgroup admitting a lift. Restriction then supplies lifts over every subgroup of it.

`IsParabolicPair` uses the images in the ambient group of the rational points of a parabolic and of its unipotent radical. The radical is taken inside the parabolic, then mapped through the parabolic inclusion. `HasCanonicalLift` gives a unique `IsEquivariantLift` for each such pair. Conjugation uses any preimage of a base element, since the kernel is central. For every such preimage \(a\) over \(g\), the conjugated pair has a unique equivariant lift and
\[
 s_{{}^g U}(gug^{-1})=a s_U(u)a^{-1}.
\]
The conjugated subgroups are literal images under the inner automorphism.

These conclusions include positive characteristic and arbitrary residue characteristic. Uniqueness among **all** continuous homomorphic sections on the radical is asserted separately when the kernel order is nonzero in the field. This includes every characteristic-zero field even when the residue characteristic divides that order. In characteristic \(p\), when the kernel order is divisible by \(p\), even the trivial extension by the additive group of \(\mathbf F_p\) can have many sections over a root group. For instance the constant coefficient on \(\mathbf F_p((t))\) is a continuous additive map to \(\mathbf F_p\), and twisting the zero section by it changes the section. This example explains the distinction and is not an additional Lean assertion.

## Uniformity and the source sequence

Fix **any** lift \(s\) on an open subgroup \(H\). There is a compact open \(B\le H\) such that every \(D\le B\) satisfies `CompatibleOn π H s D`. For every \(a\) over \(g\), whenever \(x,gxg^{-1}\in D\),
\[
 s(gxg^{-1})=a s(x)a^{-1},\qquad
 {}^a s(D)\cap s(D)=s({}^gD\cap D).
\]
On \(B\cap U\) the lift agrees with the canonical section, simultaneously for every rational parabolic, including opposites. A single sufficiently small neighborhood thus works for all the standard parabolics in Lemma 2.2. The quantifier order strengthens the indexed formulation by applying the identity of Lemma 2.3 on a single sufficiently small level and restricting it further.

For the levels \(\Gamma_j\) of the paper, the tail conclusion uses eventual containment in every identity neighborhood, as for a decreasing neighborhood basis. Mere cofinality of an enumeration would only give arbitrarily small members. Take the tail contained in \(B\) beyond the initial index. Normality under the chosen compact \(K\) gives \(K\)-equivariance. For \(A_M\) the base conjugation on the Levi is trivial, so the lifts commute on the indicated intersection. For \(M_0\) the identity applies to every pair of conjugate arguments in the intersection. To speak of an action on that fixed intersection itself one needs normalization by \(M_0\). The preliminary list on p. 4365 specifies normalization by its center. The comparison in the proof on p. 4366 uses a larger domain. The formulation here does not infer stability under the whole Levi from central normalization.

## Sources

* Kaplan and Szpruch, *A note on the representation theory of central extensions of reductive p-adic groups*, §2, pp. 4364–4366, especially the lift definition and Lemma 2.2 on p. 4365 and Lemma 2.3 on p. 4366. `kaplan-szpruch-2023-central-extensions`, SHA-256 `a1d8dd15ccce446b61ddd6f14766dbb194ade104968a776d621f64eeaf55d0cb`.
* Mœglin and Waldspurger, *Spectral Decomposition and Eisenstein Series*, Appendix I, Proposition (a) on p. 273, characteristic-zero comparison and Proposition (b) on pp. 273–274, local applicability on p. 277. `moeglin-waldspurger-1995-spectral-decomposition`, file `10.0_pp_273_277_Lifting_of_unipotent_subgroups_into_a_central_extension.pdf`, file SHA-256 `df98ed05a048038fce41550c28fabd6a4b6d9607124a65e12c537a97c8de8e61`. Here lifts include continuity as in Kaplan–Szpruch. Only parabolic radicals are treated.
* Renard, *Représentations des groupes réductifs p-adiques*, version of 9 July 2026, V.5.2(i)–(ii), p. 123 (PDF p. 129), for normality, Iwahori decomposition and normalization by the split component lattice. `renard-2026-representations-groupes-reductifs-padiques`, SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
