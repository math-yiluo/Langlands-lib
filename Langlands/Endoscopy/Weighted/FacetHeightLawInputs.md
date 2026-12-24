# Grade kernels and fibre laws of heights across fields

This module defines the subgroup of a full fixer that acts trivially on the
common grades, and the law of the height on its cosets. It states six
propositions from which, together with `TameReductionStatement` (module
`FacetModelPieces`) applied at the base position, the four clauses of
`Facet.HeightLawStatement` (module `FacetHeightLaw`) follow. It proves one
lemma, `Chart.Coordinates.Reduction.range_gradePerm`. The propositions are
stated as `Prop`-valued definitions. The module does not prove them.

The propositions are modelled on Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59
(2009), §§1.3, 3.2, §3.9, §4.1, §§4.3–4.4, Proposition 4.5, Corollary 4.6,
§§5.2–5.3 and §6.9 (17).
None of them is a literal statement of the source. Waldspurger works at
points of \(V^d_{(p)}\), defined through the cocharacter grid with
denominators prime to the residue characteristic \(p\) (§§1.3, 3.2,
pp. 1757, 1767), and at depths in \(\mathbb Z_{(p)}\), with
cosets of pro-unipotent radicals and with chosen lifts of elements of a
common normalizer. The propositions here are stated at every rational
position and depth, for grade kernels, and for all translations with common
grade maps. Each item of the section "Statements" says which part comes from
the source and which part is a new assertion.

Notation. \(K_x\) is the full fixer of a position \(x\) (the elements
satisfying `Chart.Fixes x`). \(G_{x,+}\) is its pro-unipotent radical, and
\(Z_b\) is the maximal bounded subgroup of the centre. \(K_0\) is the special
compact at \(v_0\), of mass one for the Haar measure `groupHaar` of the base
model. \(\rho_x\) is the action of \(K_x\) on all grades `t.grade x d` through
leading terms. \(H_Q\) is the height of a parabolic of `Inherited.Parabolic`.

## Definitions

- `Residual.gradePerm M` gives the permutations of all grades induced by a
  residual group.
- `Chart.Coordinates.gradeKernel f hr` is the kernel of
  `Chart.Coordinates.gradePerm` (module `FacetModelImage`), the action of the
  full fixer on the grades through leading terms. It is mapped into the rational
  points. Write \(A_x\) for it.
- `Chart.Coordinates.Reduction.range_gradePerm` (proved): a reduction of the
  full fixer onto a residual group \(M\) induces the permutation of the grades
  induced by its image in \(M\). This follows from the equivariance of the
  reduction and the surjectivity of reduction onto the grades. So the full
  fixer and \(M\) have the same image in the permutations of all grades.
- `Chart.Base.gradeKernelVolume G₀ f hr hz` is the mass of \(A_z\) for the
  Haar measure `groupHaar` of the base model `G₀` at `v₀`. That measure gives
  the full fixer at `v₀` mass one. The definition uses the coordinates `f`
  and `leading_range` of the realization `hr` at the position `z`. It needs
  only a chart, not `Inherited` or `At` data.
- `Inherited.At.gradePerm U` and `Inherited.At.gradeKernel U` are the action
  on all grades of the position, and its kernel, for the compact of `U`. The
  action goes through the reduction onto the residual group. By the
  equivariance of that reduction, this kernel is again \(A_v\).
- `Inherited.At.Inclusion.jointPerm i d` pairs this action with the action on
  the enclosing grade `t₀.grade v d` along a chart inclusion (`At.Inclusion`,
  as in §5.3 (6)). `jointKernel i d` is its kernel.
- `Inherited.Parabolic.fibreLaw J K g H` is `J.Q.heightMass K g (J.L.eval t e H)`.
  For any subgroup \(K\) this is a ratio of ambient Haar masses: the mass of
  \(\{y\in K : H_Q(gy)=\text{the evaluation of }H\}\) divided by the mass of
  \(K\). When \(K\) is measurable of positive finite mass it is the
  probability of that event for \(y\) drawn from the normalized Haar measure
  on \(K\). When \(K\) has mass zero the quotient is zero for every \(H\), so
  it is then not a probability. For example, when the ambient group of
  rational points is nondiscrete, the trivial subgroup has Haar mass zero. The subgroups used below,
  `U.gradeKernel` and `i.jointKernel d`, are open in the compact
  `U.compact.K`, so they have positive finite mass. Indeed `U.gradePerm`
  factors through the reduction `U.compact.red`, so `U.gradeKernel` contains
  its kernel, which is open (`Compact.kerOpen`). The second component of
  `i.jointPerm d` factors through the enclosing reduction composed with the
  continuous map `i.map` (`At.Inclusion.continuous_map`), so `i.jointKernel d`
  contains the intersection of two open subgroups of the compact.
- `Chart.Coordinates.GradedTranslation f v w g τ`: \(g\) satisfies
  `CarriesBounds v w`, carries the rational lattices of \(v\) onto those of
  \(w\), and acts on leading terms through the additive maps
  \(\tau_d\) from `t.grade v d` to `t.grade w d`. Its central height is free.

## Grade kernels and Waldspurger's pro-unipotent radicals

Waldspurger works with cosets of \(G_{x,+}\) and with functions on the common
finite group \(\bar G_x=K_x/G_{x,+}\). The chart framework has no
pro-unipotent radical, but it has the action on grades. The statements below
therefore use \(A_x\). The following route connects the two. Its steps (S1)–(S4)
relate the chart framework to Bruhat–Tits theory. These are additional
structural steps in the proposed argument. This module does not prove them.

- (S1) \(G_{x,+}\subseteq A_x\): the pro-unipotent radical acts trivially on
  every grade of \(x\). For a chart inclusion, the image of \(G_{x,+}\) lies in
  the pro-unipotent radical of the enclosing full fixer, so it also acts
  trivially on the enclosing grades. This requires identifying the rational
  lattices and leading maps of the chart with the Moy–Prasad filtration at
  \(x\) and its successive quotients.
- (S2) \(A_x\subseteq Z_b\,G_{x,+}\), hence \(A_x=Z_bG_{x,+}\) by (S1). An
  element of \(A_x\) has an image in \(\bar G_x\) that acts trivially on the
  Lie algebra of \(\bar G_x\) (the grade of depth zero) and on every root
  grade. With good residue characteristic (`WaldspurgerGood`), that image
  should lie in the image of \(Z_b\). This needs the kernel of the adjoint
  action of \(\bar G_x\), including its component group, to be controlled by
  the grades.
- (S3) \(Z_b\cap G_{x,+}\) does not depend on \(x\). It is the pro-unipotent
  part of \(Z_b\).
- (S4) Under the identification of \(\bar G_x\) with a group over the residue
  field common to both fields (§3.9, with the reductions of diagram (3)),
  the actions of \(\bar G_x\) on the grades agree. So the fibres of
  \(\rho_x\) correspond to cosets of the image of \(Z_b\) in the common group.

Given these steps, the consequences used below are elementary. The subgroup
\(Z_b\) is central, has height zero and lies in \(K_0\). The height is right
invariant under \(K_0\) (`LocalParabolic.height_mul_of_mem_integralPoints`).
Hence \(H_Q(gzy)=H_Q(gyz)=H_Q(gy)\) for \(z\in Z_b\). So by (S1) and (S2) the law
of \(H_Q\) on \(gA_x\) equals its law on \(gG_{x,+}\), and on every subgroup
between \(G_{x,+}\) and \(A_x\). By (S4), the permutation \(\rho_x(g)\)
determines the image of \(g\) in the common \(\bar G_x\) up to the image of
\(Z_b\). Waldspurger's function \(\mu\) of Corollary 4.6 is invariant under
that image, by the same right-invariance argument. By (S2) and (S3),
\(\mathrm{mes}(A_x)=[Z_b:Z_b\cap G_{x,+}]\,\mathrm{mes}(G_{x,+})\) with a
factor that does not depend on \(x\).

Waldspurger's heights and integrals are also normalized differently. In §4.3
(p. 1777), \(H(a)\) is defined by the condition that \(a\) acts on the apartment
by the translation of vector \(-H(a)/\log q\). The parabolic height of §4.4
(p. 1778) is defined through \(\log|\chi(l)|\) for rational characters
\(\chi\) of the Levi. Since \(\log|\chi(l)|=(\log q)(-\operatorname{ord}\chi(l))\),
the source height at a level corresponds to the valuation height of the
Library scaled by the positive factor \(\log q\). Level sets correspond, so the
indicators of heights agree. His integrals over \(G_{x,+}\) are unnormalized.
Dividing by \(\mathrm{mes}(G_{x,+})=q^{-\dim\bar G_x/2}\), which is the same
for both fields, turns them into the normalized `fibreLaw`.

## Statements

Common hypotheses. All six statements assume `WaldspurgerGood N (ringChar k)`
for the residue field \(k\) and `Module.finrank ℤ D.X ≤ N`, so the character
rank is at most \(N\). The fields are nonarchimedean local fields with residue
field \(k\).

- `GradeKernelVolumeStatement` and `SpecialTameStatement` concern one
  realized normalized chart (`C.NormalizedBy w` and `C.Realizes t`) with
  `t.Position v₀`. The first also assumes `t.Position z` and `t.Position z'`
  at the two compared positions, and a base model `G₀ : C.Base v₀` with
  coordinates `f`. The second assumes `C.Special v₀`.
- The other four statements use `Inherited` data. These share the index set
  `S`, the words `W`, the base position `v₀`, a finite-dimensional real inner product space
  `V` with a linear isomorphism `e` onto the real cocharacters, and the
  transport `t` with `t.Invariant e`, `t.Position v₀` and `t.Position v`.
  `FibreLawStatement` and `CommonTranslationStatement` also assume
  `t.Position v'`. In `KernelRefinementStatement` and
  `InclusionImageStatement` the enclosing transport `t₀` satisfies
  `t₀.Invariant e`, `t₀.Position v₀` and `t₀.Position v` as well. There the
  enclosing data use one residual group `Z₀` at \(v\), and in
  `InclusionImageStatement` the compacts of both fields use one residual
  group `Z` at \(v\).
- In `FibreLawStatement` the paired `At` data `U`, `U'` of the two fields
  use one residual group `Z` at \(v\). `CommonTranslationStatement` involves
  no `At` data.

The rational indices (positions and depths) are otherwise unrestricted.

- `GradeKernelVolumeStatement` (one field, at the level of a realized
  normalized chart with a base model at `v₀`, without residual data): for
  positions \(z,z'\),
  \(\mathrm{mes}(A_z)\sqrt{|\text{grade}_{z,0}|}=\mathrm{mes}(A_{z'})\sqrt{|\text{grade}_{z',0}|}\).
  Source: §4.1 (p. 1776), for positions \(x\in V^d_{(p)}\). There the full
  fixer has mass \(|\bar G_x|\,q^{-\dim\bar G_x/2}\) and \(G_{x,+}\) has mass
  \(q^{-\dim\bar G_x/2}\), for a single Haar measure. The grade of depth zero
  is the Lie algebra of \(\bar G_x\) over the residue field, so it has
  \(q^{\dim\bar G_x}\) elements. By (S2) and (S3), the formula for
  \(G_{x,+}\) gives the statement for such positions.
  New in the statement: it is asserted at every position. The equations of
  `Transport.Position` impose no bound on denominators; for instance a split
  transport with identity root action and zero shifts allows a root value
  \(1/p\). A proposed route for all positions is the self-dual lattice
  argument. It needs a nondegenerate invariant pairing on the Lie algebra and
  an additive character, normalized so that the annihilator of
  \(\mathfrak g_{x,r}\) is \(\mathfrak g_{x,(-r)+}\) at every \(x\) and
  \(r\). An example is a character trivial on the maximal ideal and
  nontrivial on the ring of integers, as in the maximal-ideal pairing
  `dualLieFiltration` of the module `KPLieFiltrationDual`. The normalization
  matters. On the split one-dimensional torus with the form \(XY\) and a
  character of conductor the ring of integers \(\mathcal O\), the
  annihilator of \(\pi\mathcal O\) is \(\pi^{-1}\mathcal O\), not
  \(\mathcal O\), and the form would need a factor \(\pi^{-1}\). With the
  normalized pairing, the self-dual Haar measure satisfies
  \(\mathrm{vol}(L)\,\mathrm{vol}(L^\perp)=1\) and
  \(\mathrm{vol}(L^\perp)=[L^\perp:L]\,\mathrm{vol}(L)\) for
  \(L=\mathfrak g_{x,0+}\), \(L^\perp=\mathfrak g_{x,0}\). So
  \(\mathrm{vol}(\mathfrak g_{x,0+})=|\mathfrak g_{x,0}/\mathfrak g_{x,0+}|^{-1/2}\).
  The steps to establish are the existence of such a filtration-compatible
  pairing at every position in good residue characteristic, and the transfer
  of the volume ratios from the Lie algebra to \(G_{x,+}\) (Moy–Prasad
  isomorphisms). The Lean statement asserts only the volume identity.
- `SpecialTameStatement`: at a special position (`Chart.Special`) of a
  realized normalized chart, no root value has denominator divisible by the
  residue characteristic. This is the tameness hypothesis of
  `TameReductionStatement` (module `FacetModelPieces`). Mathematically: a
  special point lies on a wall of an affine root in every relative root
  direction. The values of affine roots of a tamely ramified group lie in
  \(\frac1{2e}\mathbb Z\), up to the barycentric shifts of orbits of the local
  Dynkin diagram, and the prime factors of these denominators are bounded
  below the residue characteristic by the rank bound. This is a structural
  target of its own and is not taken from the source. Its conclusion gives
  only the denominator condition. The reductions at \(v_0\) come from
  `TameReductionStatement`, which is a separate input.
- `KernelRefinementStatement` (one field): for an inclusion
  \(i\), `fibreLaw (i.jointKernel d) g H = fibreLaw U.gradeKernel g H` for
  every \(g\). By (S1), including its part for the enclosing grades, and by
  (S2), both kernels lie between \(G_{v,+}\) and \(A_v=Z_bG_{v,+}\). So this
  is the invariance of the previous section. The source has no corresponding
  statement.
- `FibreLawStatement` (two fields; Proposition 4.5 and Corollary 4.6). Take
  `GradedTranslation`s \(m,m'\) from \(v\) to \(v'\) with a common
  \(\tau\) and with central heights evaluating a common \(b\). Take
  \(g\in K_v\) and \(g'\in K'_v\) with \(\rho_v(g)=\rho'_v(g')\). Then the
  law of \(H_Q\) on \(mgA_v\) equals the law on \(m'g'A'_v\).
  Source: Proposition 4.5 and Corollary 4.6 (pp. 1779–1783), for
  \(v,v'\in V^d_{(p)}\). There \(n_F\) is the lift of an element \(\mu\) of
  the common reduced normalizer \(N_{\rm red}\) chosen in §3.9. The
  unnormalized integral over \(G_{v,+}\) of the indicator of
  \(H_Q(n_Fxy)=H\) is a function \(\mu(H,\pi_v(x))\) of the image of \(x\) in
  the common \(\bar G_v\); this is Corollary 4.6, obtained from Proposition 4.5
  by projecting heights. The proof of Proposition 4.5 uses a Mellin
  transformation in the height and reduces the integral to double cosets of
  Iwahori subgroups. It evaluates it in the Iwahori–Hecke algebra. The
  identification across fields is Waldspurger's §4.4 (p. 1778), with the
  convention of his §4.2 (p. 1777). In §4.2 an abstract algebra has a basis
  \(T_w\) indexed by the affine Weyl group, with the usual product and the
  quadratic relation \((T_{w_i}+1)(T_{w_i}-q^{a_i})=0\), that is
  \(T_{w_i}^2=(q^{a_i}-1)T_{w_i}+q^{a_i}\). In §4.4, \(T_{w,F}\) is the
  characteristic function of the Iwahori double coset of \(w\) divided by
  the mass of the Iwahori subgroup, and \(T_w\mapsto T_{w,F}\) is an algebra
  isomorphism. Waldspurger cites Cartier, Theorem 3.6, for this. Cartier's
  printed relation (26) on p. 142 has a different sign convention: it reads
  \((C(s)-1)(C(s)+q(s))=0\) for the characteristic function \(C(s)\), with
  \(q(s)>0\) by (21). For an Iwahori subgroup of mass one, the trivial
  representation sends \(C(s)\) to \(q(s)\), so the printed relation fails
  already for split \(\mathrm{SL}_2\). The relation used here is
  Waldspurger's. In the split case it is the relation
  \(\Delta_i^2=q\cdot1+(q-1)\Delta_i\) of Iwahori–Matsumoto, Theorem 3.5
  (p. 45). Their Theorem 2.16 gives the decomposition into Iwahori double
  cosets and their §3 (Theorems 3.3 and 3.5) treats the Hecke ring. The
  action of this algebra on Iwahori-fixed vectors of smooth representations
  is Borel's §1.
  New in the statement: it is asserted at every position, for grade kernels,
  and for arbitrary `GradedTranslation`s \(m,m'\) rather than for the lifts
  \(n_F\). Outside \(V^d_{(p)}\), Corollary 4.6 itself is not available.
  Extending the fibre comparison beyond the source's domain is an additional
  obligation, and agreement of the lift maps alone does not supply it. Within
  that domain, a proposed reduction to the source has these steps.
  1. One field, compact cosets. By `At.coset_iff`, the points carrying the
     bounds of \(v\) to \(v'\) with a given central height form one right
     coset \(nK_v\), if there is one. Carrying bounds constrains only the
     root directions, so such a point need not move \(v\) to \(v'\) in the
     building. For example, on a split torus with \(v=v'=0\), a uniformizer
     carries the bounds, because the adjoint action is trivial, and has
     nonzero height. But every lift of an element of \(N_{\rm red}\) fixing
     \(0\) lies in \(K_0\) (§3.9), which consists of units. So the
     uniformizer lies in no \(\mu_FK_0\) with \(\mu\) fixing \(0\). The
     additional obligation is to find \(\mu\in N_{\rm red}\) with a lift
     \(\mu_F\) in the coset: \(\mu_F\) must carry the root bounds of \(v\) to
     those of \(v'\) and have the prescribed central height. Such a \(\mu\)
     moves \(v\) to a point \(v''\) with the same root values as \(v'\), a
     target adjusted in central directions. §6.9 (17) concerns actual motions
     of points, such as \(v\mapsto v''\). Then \(m=\mu_Fk\) with
     \(k\in K_v\).
  2. One field, cosets of \(A_v\). Suppose \(\mu_F\) is itself a
     `GradedTranslation` with grade maps \(\tau_\mu\). Comparing the
     `lattice` and `leading` fields of \(m\) and \(\mu_F\) gives
     \(\rho_v(k)=\tau_\mu^{-1}\circ\tau\). This step uses agreement of all
     leading maps, not only the coset of step 1. In particular two
     `GradedTranslation`s with the same \(\tau\) and height differ on the
     right by an element of \(A_v\).
  3. Both fields, matched lifts. One needs lifts \(\mu_F\), \(\mu_{F'}\) of
     the same \(\mu\) with the same central height and the same grade maps
     \(\tau_\mu\). If \(\mu'\in N_{\rm red}\) also has a lift \(\mu'_{F'}\)
     carrying the bounds of \(v\) to those of \(v'\) with the same height,
     then \(\mu_{F'}^{-1}\mu'_{F'}\in K'_v\) by `At.coset_iff`. So \(\mu\) may
     be taken common to both fields. The source does not state that these
     particular lifts have equal grade maps. This is also stronger than
     `CommonTranslationStatement`, whose witnesses are some matched
     translations and need not be lifts of a given \(\mu\). This matching,
     or a direct proof relating the residual factors of the lifts, is an
     additional step.
  4. Both fields, matched residual factors. Write \(m=\mu_Fk\) and
     \(m'=\mu_{F'}k'\). Steps 2 and 3 give \(\rho_v(kg)=\rho'_v(k'g')\). By
     (S4), \(\pi_v(kg)\) and \(\pi'_v(k'g')\) then agree in the common
     \(\bar G_v\) up to the image of \(Z_b\). By the invariance of \(\mu\)
     under that image, and by the conversion of heights and normalizations
     above, the two `fibreLaw` values agree.
  The uniqueness argument of step 2 applies only after the matched lifts of
  step 3 have been obtained.
- `CommonTranslationStatement` (two fields): if both fields have points
  satisfying `CarriesBounds v v'` with central heights evaluating \(b\), then
  they have `GradedTranslation`s with a common \(\tau\) and the same heights.
  The witnesses \(\tau,m,m'\) are existential and need not be related to
  \(n,n'\). Source: §6.9 (17) and its proof (pp. 1808–1809) write any element
  moving a point \(v_1\) of the building to a point \(v_2\) as an element of
  \(\mu_F G_{v_1}\) with \(\mu\in N_{\rm red}\). The proof uses equality of
  images of actual points of the building. §3.9 (pp. 1773–1774) gives the
  reduction of fixer lifts (diagram (3)) and the conjugation of reductive
  quotients by \(\mathrm{Ad}(\mu_F)\) (diagram (4)). New in the statement:
  the conclusion gives two rational points, one in each field, that are
  `GradedTranslation`s from \(v\) to \(v'\) (they carry the depth bounds and
  the rational lattices of \(v\) to those of \(v'\)), have the prescribed
  central height, and act on leading terms through one common family of
  grade maps \(\tau\). The statement imposes no membership in a normalizer and no
  compatibility with a specified lift. Neither diagram of §3.9 identifies
  the action on every rational grade, and conjugation of the reductive
  quotient does not determine it. In split \(\mathrm{SL}_2\) at an interior
  point of an alcove the reductive quotient is a torus. A diagonal unit with
  residue \(a\), \(a^2\neq1\), acts trivially on it by conjugation but
  multiplies a root grade by \(a^2\).
  Proposed construction, not part of the statement: produce the witnesses as
  normalizer lifts built from the common data of the chart. Take a lift of
  the Weyl part of \(\mu\) by root subgroup elements with integral structure
  constants, times a translation part evaluated at the uniformizer of the
  frame. Choose the translation part to carry the root bounds of \(v\) to
  those of \(v'\) and to have the prescribed central height, possibly
  towards a target adjusted in central directions; carrying bounds
  constrains only the root directions, so a point carrying the bounds need
  not move \(v\) to \(v'\) (step 1 of the previous item). If the chart
  equations show that such lifts act on every grade through maps determined
  by the common data, they are witnesses. Other witnesses may exist and need
  not lie in a normalizer. For example, in identical split
  \(\mathrm{SL}_2\) charts at \(v=v'=0\) with \(b=0\), the unipotent element
  \(\begin{pmatrix}1&1\\0&1\end{pmatrix}\) in both fields preserves every
  lattice with the same grade maps and height zero.
- `InclusionImageStatement` (two fields): for inclusions \(i\), \(i'\) of
  the compacts of the two fields into enclosing compacts with common data,
  `(i.jointPerm d).range = (i'.jointPerm d).range`. Source: §5.2 (p. 1785)
  gives the grade projection at tame indices, and §5.3 (pp. 1786,
  1789–1790) treats the inclusion of a Levi subgroup at
  \((v,r)\in V^d_{(p)}\times\mathbb Z_{(p)}\). In the proof of §5.3 (6), an
  element of the Levi acts through its reduction in the enclosing group,
  which motivates the second component of `jointPerm`. New in the statement:
  `At.Inclusion` (module `FacetHeightLaw`) has no Levi hypothesis and no
  denominator hypothesis, and the equality is asserted for every rational
  depth \(d\) and every such inclusion. This extension is a new assertion to
  be proved.

## Derivation of `HeightLawStatement`

Write \(U,U'\) for the two compacts over the common residual group \(Z\).

**Clause 1 (volumes).** `At.volume U` is \(\mathrm{mes}(K_v)=[K_v:A_v]\,\mathrm{mes}(A_v)\).
Here \([K_v:A_v]=|\rho_v(K_v)|\), and \(\rho_v(K_v)\) is the image of
`Z.H` in the permutations of the grades, by the argument of
`Reduction.range_gradePerm` applied to the compact's reduction. At \(v_0\),
\(\mathrm{mes}(K_0)=1\). Apply `GradeKernelVolumeStatement` to the chart,
base, coordinates and realization of `Y`. This clause uses
`TameReductionStatement` from `FacetModelPieces` as a separate input at
\(v_0\). `SpecialTameStatement` gives only its denominator hypothesis there.
`TameReductionStatement` then gives a residual group \(M\) at \(v_0\) with
reductions from both fields, so
\(|\rho_{v_0}(K_0)|=|\)`M.gradePerm.range`\(|\) in both fields.
`GradeKernelVolumeStatement` with \(z=v\), \(z'=v_0\) then gives

\[
\mathrm{mes}(K_v)=\frac{|\texttt{Z.gradePerm.range}|}{|\texttt{M.gradePerm.range}|}
\sqrt{\frac{|\text{grade}_{v_0,0}|}{|\text{grade}_{v,0}|}},
\]

the same for both fields. The grades of depth zero are finite, being
images of compact lattices under leading maps with open kernels. The same
computation works for any realized chart with a base model. The full fixer at
a position \(v\) then has mass
\(|\rho_v(K_v)|\,|\rho_{v_0}(K_0)|^{-1}\sqrt{|\text{grade}_{v_0,0}|/|\text{grade}_{v,0}|}\).
So a comparison of these masses across fields reduces to comparing the
cardinalities of the images \(\rho_v(K_v)\) and \(\rho_{v_0}(K_0)\).

**Clause 3 (joint laws along inclusions).** Let \(B\) be
`i.jointKernel d`, a normal subgroup of finite index in \(K_v\) on whose
cosets the joint action is constant. Splitting \(K_v\) into cosets of \(B\),
`outerMass U i d H σ` is \([K_v:B]^{-1}\) times the sum of
`fibreLaw B x H` over the cosets \(xB\) whose enclosing permutation is
\(\sigma\). By `KernelRefinementStatement` each term is
`fibreLaw U.gradeKernel x H`. By `FibreLawStatement` with
\(m=m'=1\), \(v'=v\), \(\tau=\mathrm{id}\) and \(b=0\), that term depends
only on \(\rho_v(x)\), and in the same way in both fields. So the sum runs over
the pairs in the range of `i.jointPerm d` with second component \(\sigma\).
By `InclusionImageStatement` this range is the same in both fields.

**Clause 2 (joint laws).** This is clause 3 for the identity inclusions
`At.Inclusion.refl`, by `outerMass_refl`.

**Clause 4 (translated laws).** `CommonTranslationStatement` gives
\(\tau\), \(m\), \(m'\) for \(n\), \(n'\). By `At.coset_iff`, \(m\in nK_v\).
Left translation by an element of \(K_v\) preserves the Haar measure, so
`J.mass U n H = J.mass U m H`, and likewise in the other field. Splitting
\(K_v\) into cosets of \(A_v\) writes this mass as \([K_v:A_v]^{-1}\) times
the sum of `fibreLaw U.gradeKernel (m * g) H` over \(K_v/A_v\).
`FibreLawStatement` matches the terms of the two fields with the same
\(\rho_v(g)\). Both images \(\rho_v(K_v)\) are the image of `Z.H`, since
the reductions of the two compacts are onto `Z.H` and equivariant.

## Sources

- J.-L. Waldspurger, *Endoscopie et changement de caractéristique :
  intégrales orbitales pondérées*, Ann. Inst. Fourier 59 (2009), no. 5,
  1753–1818: §§1.3, 3.2 (the sets \(V^d_{(p)}\), pp. 1757, 1767); §3.9
  (lifts of \(N_{\rm red}\) and diagrams (3), (4), pp. 1773–1774); §4.1
  (masses of \(G_{d,v}\) and \(G_{d,v,+}\), p. 1776); §4.3 (the translation
  vector \(H(a)\), p. 1777); §4.4 (the Iwahori–Hecke algebra and the
  parabolic height, pp. 1778–1779); Proposition 4.5 and Corollary 4.6
  (pp. 1779–1783); §5.2 (p. 1785); §5.3 and (6) (pp. 1786, 1789–1790);
  §6.9 (17) (pp. 1808–1809).
- P. Cartier, *Representations of p-adic groups: a survey*, Proc. Sympos.
  Pure Math. XXXIII, Part 1 (1979), 111–155, Theorem 3.6 (p. 142: the basis
  of double cosets of an Iwahori subgroup, reduced products and braid
  relations), cited in Waldspurger §§4.2, 4.4. Its printed quadratic
  relation (26) has a sign convention different from Waldspurger's §4.2,
  which is the one used here.
- N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the
  structure of the Hecke rings of p-adic Chevalley groups*, Publ. Math.
  IHÉS 25 (1965), 5–48: Theorem 2.16 (p. 36, the decomposition of the group
  into double cosets of the Iwahori subgroup; Theorem 2.5, p. 31, is a
  factorization of the Iwahori subgroup itself) and §3, Theorems 3.3 and 3.5
  (pp. 43–46, the structure of the Hecke ring; Theorem 3.5, p. 45, gives
  \(\Delta_i^2=q\cdot1+(q-1)\Delta_i\)).
- A. Borel, *Admissible representations of a semi-simple group over a local
  field with vectors fixed under an Iwahori subgroup*, Invent. Math. 35
  (1976), 233–259: §§1.1–1.3 (pp. 235–236, the convolution algebra of a
  compact open subgroup of mass one and its action on fixed vectors).
