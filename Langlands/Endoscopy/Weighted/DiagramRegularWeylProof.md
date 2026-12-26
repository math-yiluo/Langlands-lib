# Proof: Weyl transport of regular twisted torus points

`Langlands.Endoscopy.Weighted.diagramRegularWeyl` proves exactly
`DiagramRegularWeylStatement.{u, v}` from the unchanged module
[`Langlands.Endoscopy.Weighted.DiagramRegularWeyl`](DiagramRegularWeyl.md). The statement's
Markdown explains its source, Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§§2.5–2.6. The Lean proof follows the argument sketched there. The helper results are in the
namespace `Langlands.Endoscopy.Weighted.DiagramRegularWeylProof`. The module imports the
proof `Langlands.Endoscopy.Weighted.diagramPinnedNormalizer` of
`DiagramPinnedNormalizerStatement`.

Notation. \(A\) is the separable closure \(\bar F\) of \(F\). All groups below are groups
of \(A\)-points:

- \(i:T\to G\) is the reference torus `D.t`, and \(v:C\to G\) is `D.p ≫ D.i ≫ D.incl`;
- \(R\) is the image of the torus `D.r` of \(C\), and \(\alpha\) and \(\theta\) are the
  actions of `D.α` and `D.θ`;
- \(q\) is `diagramExtensionPoints D.ξ`, and \(d(a)=\) `B.left (i a) O.δ`;
- \(W\) is `diagramFixedWeyl R v i`.

## Group-theoretic part

The section `Abstract` works with arbitrary groups \(C,T,U,G\), a twisted space `B` over
\(G\) and an origin \(\delta\). Its hypotheses are the ones the geometric section supplies.

- **Twisted-space identities.** `left_ad`, `conj_left` and `left_inj` show that
  \(g\) conjugates \(d(a)\) to the point with coordinate \(g^{-1}\,i(a)\,\mathrm{ad}_\delta(g)\).
  `mem_centralizer_left` characterizes the centralizer of a point by its coordinate.
  `conj_mem_centralizer_conj` and `mem_centralizer_of_conj` say that conjugating a point
  conjugates its centralizer.
- **`comap_eq` (abstract part 1).** The hypotheses are:
  - \(T\) is commutative and \(v(R)\subseteq i(T)\);
  - \(\ker v\) is central and killed by some \(N\);
  - every element of \(R\) is an \(N\)-th power in \(R\);
  - \(R\) is its own centralizer in \(C\).

  Then \(v^{-1}(i(T))=R\). Let \(c\in v^{-1}(i(T))\) and \(r=s^N\) with \(s\in R\). The
  commutator \(z=csc^{-1}s^{-1}\) lies in \(\ker v\), because \(i(T)\) is commutative. Since
  \(z\) is central, \(cs^Nc^{-1}s^{-N}=z^N=1\). So \(c\) commutes with \(R\) and lies in
  \(R\).
- **Part 2.** `weyl_comm_alpha` shows that every \(w\in W\) commutes with \(\alpha\). Here
  \(i\alpha=\mathrm{ad}_\delta i\), and \(\mathrm{ad}_\delta\) fixes \(v(C)\). The hypothesis on
  \(q\) says \(\ker q=\{y\,\alpha(y)^{-1}\}\). `weyl_q` shows that \(w\) preserves \(\ker q\),
  and `weyl_preserves` deduces that \(w\) preserves the fibres of \(q\).
- **Centralizers.** The hypothesis `hcent` is used with a set \(N\subseteq T\) of
  \(\alpha\)-fixed elements: anything commuting with \(i(N)\) lies in \(i(T)\).
  - `i_mem_centralizer`: \(i(n)\) centralizes every \(d(a)\) when \(\alpha n=n\).
  - `centralizer_le`: a commutative centralizer of \(d(a)\) therefore lies in \(i(T)\).
  - `conj_mem_range_of`: if \(g^{-1}i(N)g\subseteq i(T)\), then \(g\) normalizes \(i(T)\).
- **Conjugation automorphisms.** `conjAut` is the automorphism of \(T\) induced by an
  element normalizing \(i(T)\) in both directions, with `conjAut_apply`. `map_conj_eq`: if
  \(v(n)\) normalizes \(i(T)\), then conjugation by \(n\) preserves \(R\). This uses
  \(v^{-1}(i(T))=R\).
- **`transport` (part 3, second clause).** From \(g^{-1}d(a)g=d(b)\) we get
  \(g^{-1}i(a)\,\mathrm{ad}_\delta(g)=i(b)\).
  1. Conjugation by \(g\) maps the centralizer of \(d(b)\) into that of \(d(a)\). Both
     centralizers contain \(i(N)\), and the centralizer of \(d(a)\) is commutative. Hence
     `hcent` gives \(g\,i(N)g^{-1}\subseteq i(T)\) and \(g^{-1}i(N)g\subseteq i(T)\), and
     `conj_mem_range_of` shows that \(g\) normalizes \(i(T)\) in both directions.
  2. The relation \(\mathrm{ad}_\delta(g)=i(a)^{-1}g\,i(b)\) gives
     \(\mathrm{ad}_\delta(g\,i(x)g^{-1})=g\,i(\alpha x)g^{-1}\).
  3. The lifting hypothesis `hlift` now writes \(g=v(n)\,i(s)\). The automorphism \(w\) of
     conjugation by \(g\) on \(T\) is also conjugation by \(v(n)\), so \(w\in W\) by
     `map_conj_eq`.
  4. Finally \(w(b)=a\cdot w(\alpha(s)s^{-1})\) and \(q(\alpha(s)s^{-1})=1\). So `weyl_q`
     gives \(q(wb)=q(a)\).
- **`unique` (part 3, third clause).** Let \(w\in W\) be realized by \(v(n)\), with
  \(q(wa)=q(a)\). Then \(wa=y\,\alpha(y)^{-1}a\) for some \(y\). Choose \(t\) with
  \(w(t)=y^{-1}\). A computation with `mem_centralizer_left` shows that \(v(n)\,i(t)\)
  centralizes \(d(a)\). By `centralizer_le`, \(v(n)\in i(T)\), so \(w\) is trivial.
- **`core`** combines `weyl_preserves`, `centralizer_le`, `transport` and `unique` into
  parts 2 and 3 of the statement.

## Geometric inputs

The section `Geometric` supplies the hypotheses of `core` for a `DiagramReference`. Points
over \(A\) are compared with rational points over \(\bar F\) through
`GaloisPointComparison.baseChangeCoeffEquiv` and `baseChangeCoeffEquiv_map`.

- **Basic facts.**
  - `torus_comm`: \(T\) is commutative.
  - `t_injective`: \(i\) is injective, since a maximal torus is a closed subgroup.
  - `t_alpha`: \(i\alpha=\theta i\), from `D.restrict`.
  - `v_fixed`: \(\theta\) fixes \(v(C)\), by
    `FixedLeviCentralizerProof.comp_hom_eq_of_isConnectedFixed`.
  - `ad_eq`: \(\mathrm{ad}_\delta=\theta\), from `O.action`.
- **The kernel of \(v\).** `incl_mono` shows that the inclusion of the fixed group is a
  monomorphism, so `kernel_p` reduces the kernel of \(v\) to the kernel of `D.p`. That
  kernel is central (`kernel_central`, by `IsCentralIsogeny.mem_center_of_comp_eq_one`). It
  is killed by some \(N>0\) (`kernel_pow`, by `exists_pow_eq_one_kernel`).
- **The torus of the cover.**
  - `pi_units_divisible`, `divisible_of_equiv` and `rationalPoints_divisible`: points of a
    split torus over an algebraically closed field are \(N\)-divisible.
  - `torus_divisible`: hence \(R\) is \(N\)-divisible, since `D.R` splits over \(\bar F\)
    (`GaloisPinningData.isSplitTorus_separableClosure`).
  - `fixes_of_commute`: over an algebraically closed field, let `j : H ⟶ G` be a
    homomorphism from a reduced group locally of finite type to a separated group. A point
    commuting with all points of the image of `j` satisfies `j ≫ int g = j`
    (`hom_ext_rationalPoints`).
  - `torus_self`: \(R\) is its own centralizer in \(C\). Over \(\bar F\), the base change of
    `D.r` is a maximal torus (`maximalTorusBaseChangeForward`) of a connected reductive group
    (`connectedReductiveFieldExtensionStatement`). It is its own centralizer
    (`maximalTorusCentralizer`).
- **Part 1.** `comap_torus` applies `comap_eq` with `D.weyl.torus` and the facts above.
- **The regular direction.** `regular_cent` takes the cocharacter \(\nu\) of
  `HasFixedRegularDirection`. It lets \(N\) be the image of \(\nu\) on
  \(\mathbb G_m(\bar F)\), and proves three facts.
  - \(N\) is fixed by \(\alpha\), because \(\nu\) is.
  - An element commuting with \(i(N)\) lies in \(i(T)\). By `fixes_of_commute` it lies in
    the torus centralizer of \(\nu\), which is represented by the base change of \(i\).
  - Every point of \(i(N)\) is the image of a point of the fixed group. The cocharacter
    \(i\nu\) is fixed by \(\theta\), and \(\mathbb G_m\) is connected. So
    `FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed`, applied to
    `IsConnectedFixed.baseChange`, lifts \(i\nu\) to the fixed group.
- **Normalizers over an algebraically closed field.** Let \(t\) be a monomorphism from a
  smooth commutative group with \(Z(t)=t\).
  - `exists_factor_of_normalizes`, `cancel_torus` and `exists_normalizing`: a point
    normalizing the points of \(t\) in both directions is a normalizing point
    (`IsNormalizingPoint`) for some automorphism \(w\) of the torus.
  - `normalizing_comm`: if conjugation by the point also commutes with \(\theta\) on the
    torus, then \(w\) commutes with the restriction \(\theta_T\).
- **`pinned_lift`.** Let \(G\) be a group over an algebraically closed field of
  characteristic zero, with a split pinning \(p\) and a pinning automorphism \(\theta\) of
  finite order. Let `j : J ⟶ G` be its neutral fixed group. Take a point \(g\) as above,
  acting on the torus by \(w\).
  1. `diagramPinnedNormalizer` gives \(y\in J\) whose image acts on the torus by the same
     \(w\).
  2. Then \(j(y)^{-1}g\) centralizes the torus, so it lies in the torus
     (`maximalTorusCentralizer`).
  3. Hence \(g=j(y)\,s\) with \(s\) a torus point.
- **`lift_fixed`** transfers this to \(A\)-points. `D.HasPinning` gives a pinning of the
  base change \(G_{\bar F}\) with automorphism \(\theta_{\bar F}\), and a chart \(c\) of the
  base-changed torus. `Functor.mapAut` is a monoid homomorphism, so \(\theta^m=1\) gives
  \(\theta_{\bar F}^m=1\). `IsConnectedFixed.baseChange` gives the neutral fixed group over
  \(\bar F\), and the chart \(c\) moves torus points between the two descriptions. Let
  \(g\in G(A)\) normalize \(i(T)\) in both directions with
  \(\theta(g\,i(x)g^{-1})=g\,\theta(i(x))\,g^{-1}\). Then \(g=\mathrm{incl}(y)\,i(s)\) for a
  point \(y\) of the fixed group.
- **`weyl_lift`** proves the lifting hypothesis of `core`.
  1. Start from `lift_fixed`.
  2. Write \(y=c\cdot\iota(e)\), where \(\iota\) is `D.i`, \(c\) is central in the fixed
     group and \(e\) is a point of its derived group
     (`IsConnectedReductive.exists_central_mul_derived`, applied to `D.cover`).
  3. Write \(e=p(n)\) with \(n\in C\) (`affinePointsTarget_surjective_of_isAlgClosed`). The
     cover `D.p` is a central isogeny, hence surjective, locally of finite presentation and
     finite.
  4. The image \(\mathrm{incl}(c)\) commutes with the image of the fixed group, in particular
     with \(i(N)\), so it equals some \(i(s_1)\) by `regular_cent`.
  5. It also commutes with \(\mathrm{incl}(\iota(p(n)))=v(n)\). Therefore
     \(g=v(n)\,i(s_1s)\).

## The theorem

`diagramRegularWeyl` proves part 1 by `comap_torus`. It proves parts 2 and 3 by `core`, with:

- \(i\alpha=\mathrm{ad}_\delta i\) and \(\mathrm{ad}_\delta v=v\), from `t_alpha`, `v_fixed`
  and `ad_eq`;
- the kernel description `D.quotient.2`;
- the set \(N\) and its centralizer property from `regular_cent`;
- the lifting hypothesis from `weyl_lift`. The bound \(\theta^m=1\) there comes from
  `O.tame`, and `ad_eq` turns \(\mathrm{ad}_\delta\) into \(\theta\).
