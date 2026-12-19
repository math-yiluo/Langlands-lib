# The Levi subgroups of the faces of the chambers of the centralizer

`Langlands.Endoscopy.Weighted.faceLevi` proves
[`FaceLeviStatement`](CentralizerCover.md) for all universes `u v w w'`.

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146 (`waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
There, the Levi subgroup \(L_Q\) attached to a face \(Q\) of the chambers of
\(\mathfrak a_R\) is the centralizer in \(D\) of a cocharacter of \(A_R\) whose
vector lies in the face. The statement asks, for an arrangement `A` of the
centralizer descent and a face `Q ∈ faces A.R (A.Rr.subtorusSpace A.V.f)`,
for a `FaceLevi A.Rr A.V Q`
(`Langlands.Endoscopy.Weighted.CentralizerFace`). This is a cocharacter `ν`
of the torus `A.V.torus` with `posSet A.R (A.Rr.vector (ν ≫ A.V.f)) = Q`,
an affine group scheme `group` with a map `incl : group ⟶ P.D` representing
`Dynamic.centralizer (CommGroupScheme.groupHom (ν ≫ A.V.f) ≫ A.i₀)`, and a
map `rL : L.R ⟶ group` with `rL ≫ incl = L.l ≫ L.p`.

**Source for the heights on these Levi subgroups.** The reference to §4.4,
pp. 146–147 in [LeviFaceCocharacters](LeviFaceCocharacters.md),
[LeviFaceHeightProof](LeviFaceHeightProof.md) and [LeviFaceHeight](LeviFaceHeight.md)
is to the 2009 article *À propos du lemme fondamental pondéré tordu*, as in
[CentralizerFace](CentralizerFace.md). The title *L'endoscopie tordue n'est pas
si tordue: intégrales orbitales* accompanying that reference belongs to a
different work, Waldspurger's 2006 manuscript.

The proof has two parts. The first is elementary Euclidean geometry: it finds
a cocharacter \(\nu\) whose vector has the same positive roots as a given point
\(h\) of \(\mathfrak a_R\). The second takes the closed representative of the
dynamic centralizer of \(\nu\) and factors the inclusion of \(R\) through it.

## An element of a subgroup with a prescribed sign pattern

Let \(E\) be a real inner product space and \(\Lambda\) an additive subgroup
of \(E\). `orthogonalSubgroup Λ α` is the subgroup of \(x\in\Lambda\) with
\(\langle\alpha,x\rangle=0\).

* `exists_mem_inner_mul_pos`: let \(h\) be in the real span of \(\Lambda\) and
  let \(R\) be a finite set. Then some \(x\in\Lambda\) has
  \(\langle\alpha,x\rangle\langle\alpha,h\rangle>0\) for every \(\alpha\in R\)
  with \(\langle\alpha,h\rangle\neq0\). Write \(h=\sum_k t_k g_k\) with
  \(g_k\in\Lambda\) and take \(x=\sum_k\lfloor Nt_k\rfloor g_k\). Then
  \(|\langle\alpha,x\rangle-N\langle\alpha,h\rangle|\le
  M_\alpha=\sum_k|\langle\alpha,g_k\rangle|\). For \(N\) with
  \(M_\alpha<N|\langle\alpha,h\rangle|\) for every such \(\alpha\) (all large
  \(N\), by `Filter.eventually_all_finset`), \(\langle\alpha,x\rangle\) has
  the sign of \(\langle\alpha,h\rangle\).
* `mem_span_orthogonalSubgroup`: suppose \(\langle\alpha,\cdot\rangle\) takes
  integer values on \(\Lambda\). Let \(h\) be in the real span of \(\Lambda\)
  with \(\langle\alpha,h\rangle=0\). Then \(h\) is in the real span of
  `orthogonalSubgroup Λ α`. If \(\alpha\) is orthogonal to all of \(\Lambda\)
  this is span monotonicity. Otherwise pick \(x_0\in\Lambda\) with
  \(m=\langle\alpha,x_0\rangle\neq0\), an integer \(n_0\). The linear map
  \(\pi(y)=y-(\langle\alpha,y\rangle/m)\,x_0\) fixes \(h\). For \(x\in\Lambda\)
  with \(\langle\alpha,x\rangle=n\) it gives
  \(\pi(x)=m^{-1}(n_0x-nx_0)\), and \(n_0x-nx_0\) lies in
  `orthogonalSubgroup Λ α`. So \(\pi\) maps the span of \(\Lambda\) into the
  span of `orthogonalSubgroup Λ α`.
* `exists_mem_posSet_eq`: suppose every \(\langle\alpha,\cdot\rangle\),
  \(\alpha\in R\), takes integer values on \(\Lambda\). Then every \(h\) in the
  real span of \(\Lambda\) has `posSet R x = posSet R h` for some
  \(x\in\Lambda\). The proof is by induction on a finite set \(Z\subseteq R\)
  of roots vanishing at \(h\). The claim is that some \(x\in\Lambda\) vanishes
  on \(Z\) and has \(\langle\alpha,x\rangle\langle\alpha,h\rangle>0\) for
  every \(\alpha\in R\) with \(\langle\alpha,h\rangle\neq0\). The empty case
  is `exists_mem_inner_mul_pos`. In the inductive step, \(\Lambda\) is replaced
  by `orthogonalSubgroup Λ α₀` through `mem_span_orthogonalSubgroup`. Applied
  to the set of all roots vanishing at \(h\), this gives the same positive
  roots.

## Cocharacters of the torus of an arrangement

Fix a root realization `Rr : RootRealization i R`, with
`Rr.vector : cocharacterLattice A₀ → E`.

* The local `vectorHom` in `RootRealization.exists_cocharacter_posSet_eq` is the additive map
  \(\nu\mapsto\) `Rr.vector (ν ≫ f)` on the cocharacters of a torus
  `f : A ⟶ A₀`. Additivity follows from `Preadditive.add_comp` and the
  additivity of `Rr.vector`. By definition the real span of its range is
  `Rr.subtorusSpace f`. The same map is defined as
  [`RootRealization.vectorHom Rr f`](LeviFaceHeightProof.md).
* `RootRealization.exists_inner_vector_eq_int`: every root \(\alpha\in R\)
  pairs integrally with every `Rr.vector c`. By `Rr.roots`, either
  \(\alpha\) is an auxiliary root, orthogonal to `Rr.space` by `Rr.padSpan`,
  and the pairing is \(0\). Or \(\alpha\) realizes a relative root \(\chi\), and
  the pairing is `latticePairing A₀ χ c`.
* `RootRealization.exists_cocharacter_posSet_eq`: for `h` in
  `Rr.subtorusSpace f` there is a cocharacter `ν` of `A` with
  `posSet R (Rr.vector (ν ≫ f)) = posSet R h`. This is `exists_mem_posSet_eq`
  for the range of `vectorHom`.

## The face Levi subgroup

In `faceLevi`, a face `Q` is `posSet A.R h` for some `h` in
`A.Rr.subtorusSpace A.V.f` (definition of `faces`), and
`RootRealization.exists_cocharacter_posSet_eq` gives `ν` with the field
`face`. Let \(\chi\) be `CommGroupScheme.groupHom (ν ≫ A.V.f) ≫ A.i₀`.

* `group` is `Dynamic.Affine.centralizerScheme χ` and `incl` is
  `Dynamic.Affine.centralizerHom χ`
  (`Langlands.GroupScheme.Dynamic.AffineRepresentability`).
  `Dynamic.Affine.isRepresentedBy_centralizerHom` gives `represents`. The
  closed-subgroup property `Dynamic.Affine.isClosedSubgroup_centralizerHom`
  makes `incl` an affine morphism, which gives `affine`.
* The range of `L.l ≫ L.p` is the centralizer of the torus \(A_R\) in \(D\),
  by the field `A.V.centralizer`. That torus centralizer lies in the dynamic
  centralizer of every cocharacter of \(A_R\), by
  `torusCentralizer_le_dynamicCentralizer`
  (`Langlands.GroupScheme.Rational.TorusCentralizer`). So `L.l ≫ L.p`
  factors through the represented subgroup: `rL` is
  `SubgroupFunctor.IsRepresentedBy.factorHom`, and `inLevi` is
  `SubgroupFunctor.IsRepresentedBy.factorHom_comp`.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound`.
