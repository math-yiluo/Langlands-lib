# Tensor factorization of irreducible unitary representations of finite products

Folland, *A Course in Abstract Harmonic Analysis*, second edition, CRC Press 2015 (source
`folland-2015-abstract-harmonic-analysis-second`), §7.3, proves two facts about a product
$G_1\times G_2$ of locally compact groups:

* Theorem 7.17 (printed p. 237): if $G_1$ or $G_2$ is type I, every irreducible
  representation of $G_1\times G_2$ is equivalent to an outer tensor product
  $\pi_1\otimes\pi_2$ of irreducible representations of the factors.
* Corollary 7.14 (printed p. 236): for irreducible $\pi_1,\pi_1'$ and $\pi_2,\pi_2'$,
  $\pi_1\otimes\pi_2$ is unitarily equivalent to $\pi_1'\otimes\pi_2'$ if and only if each
  $\pi_i$ is equivalent to $\pi_i'$.

This module proves the analogous facts for a finite product $\prod_{i\in\iota}G_i$ of
topological groups. Outer tensor products are expressed by `TensorRealization` and
`IsTensorProduct` from the module `Langlands.Representation.RealReductive.TensorRealization`.

## Hypothesis on the factors

The existence theorem assumes that every factor $G_i$ satisfies
`Langlands.Analysis.PrimaryRepresentationsHaveIrreducibleSubspace.{w} (G i)`. This says:
every unitary representation of $G_i$ on a nonzero Hilbert space in the universe of
$H_\pi$ that is primary and has continuous orbit maps has an irreducible closed invariant
subspace. Here primary means that the centre of the commutant consists of scalars. This is
weaker than Folland's type I condition, which says that every primary representation is a
multiple of an irreducible one. The proof below uses the hypothesis for every factor, while
Folland's theorem needs a type I hypothesis on only one of the two factors.

`RealReductiveGroup.primaryRepresentationsHaveIrreducibleSubspace` proves that a real
reductive group (`RealReductiveGroup 𝔸 G`) satisfies the hypothesis in every Hilbert space
universe. The proof copies the setup of
`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary`: the group is Hausdorff,
second countable and locally compact, with Borel σ-algebra and Haar measure.
`hasIsotypicPolynomialIdentities_of_isStarPolar`, applied to the complex matrix
realization, gives a compact subgroup with isotypic polynomial identities. The Library
theorem `Langlands.isotypicPolynomialIdentityPrimaryOccurrence` then gives the conclusion.

## Main results

* `exists_isTensorProduct` (existence): suppose every factor satisfies the hypothesis
  above, and let $\pi$ be an irreducible unitary representation of $\prod_i G_i$. Then
  there are irreducible unitary representations $\tau_i$ of the factors, on Hilbert spaces
  in the universe of $H_\pi$, such that `IsTensorProduct π τ` holds.
* `exists_isTensorProduct_of_realReductive`: the same conclusion when every $G_i$ is a
  topological group carrying a `RealReductiveGroup (𝔸 i) (G i)` structure.
* `isTensorProduct_of_factorsOccur` (the form with prescribed factors): suppose $\pi$ is
  irreducible and unitary, each $\tau_i$ is irreducible and unitary, and `FactorsOccur π τ`
  holds. Then `IsTensorProduct π τ`. Here `FactorsOccur π τ` says that for every $i$ some
  nonzero bounded intertwiner goes from $\tau_i$ to the restriction of $\pi$ along
  `MonoidHom.mulSingle G i`.
* `TensorRealization.exists_linearIsometryEquiv_factor` (uniqueness): let $\pi$ be
  irreducible and unitary, and let `R : TensorRealization π τ` and
  `R' : TensorRealization π τ'` be two realizations with unitary factors. Then for every
  $i$ there is a surjective linear isometry $H_{\tau'_i}\to H_{\tau_i}$ intertwining
  $\tau'_i$ with $\tau_i$. `TensorRealization.isEquivalent_factor` restates this as
  `(τ i).IsEquivalent (τ' i)`.

## Constructions on Hilbert representations

* `restrictHom π f hf`: the representation $k\mapsto\pi(f(k))$ on $H_\pi$, for a continuous
  homomorphism $f$.
* `invariantSubrepresentation π W hW hinv`: the representation on a closed invariant subspace $W$.
  `isUnitary_invariantSubrepresentation` says it is unitary when $\pi$ is.
  `isIrreducible_invariantSubrepresentation` says it is irreducible when $W$ satisfies
  `Langlands.Analysis.IsIrreducibleInvariantSubspace`. A closed invariant subspace of $W$
  maps to a closed invariant subspace of $H_\pi$ contained in $W$.

## Splitting off one factor

A `FactorSplitting ρ τ K` consists of the following data:

* an irreducible unitary representation $\rho$ of a group $A$;
* commuting homomorphisms $\mathrm{left}:H\to A$ and $\mathrm{right}:K\to A$ (the second
  continuous) with $A=\mathrm{left}(H)\,\mathrm{right}(K)$;
* an irreducible unitary representation $\tau$ of $H$;
* a unit vector $e$ of $\tau$.

The multiplicity space `intertwiners` consists of the bounded intertwiners $T$ from $\tau$
to $\rho\circ\mathrm{left}$, with the operator norm. The results are:

* `inner_apply`: $\langle Tw,T'w'\rangle=\langle Te,T'e\rangle\langle w,w'\rangle$. The
  operator $T^*T'$ commutes with $\tau$, so it is a scalar by Schur's lemma
  (`exists_eq_scalar_of_unitary_commute`).
* `eval`: $T\mapsto Te$ is therefore an isometry
  (`boundedIntertwinerEvaluationIsometry`). Its range `space` is closed. It is invariant
  under $\rho\circ\mathrm{right}$, because $\rho(\mathrm{right}(k))\,T$ is again an
  intertwiner (`right_mem`). `rep` is the representation of $K$ on `space`; it is unitary
  (`isUnitary_rep`).
* `mul w v` sends $w\in H_\tau$ and $v\in$ `space` to $T_v w$, where $T_v$ is the
  intertwiner with $T_v e=v$. `mul` is a continuous bilinear map. By `inner_mul`,
  $\langle\mathrm{mul}(w,v),\mathrm{mul}(w',v')\rangle=\langle w,w'\rangle\langle
  v,v'\rangle$. By `mul_equivariant`,
  $\rho(\mathrm{left}(h)\,\mathrm{right}(k))\,\mathrm{mul}(w,v)=
  \mathrm{mul}(\tau(h)w,\mathrm{rep}(k)v)$.
* `dense_mul`: if some intertwiner is nonzero, then the images of `mul` span a dense
  subspace. This follows from `span_boundedIntertwiners_eq_top`, which uses the
  irreducibility of $\rho$.
* `isIrreducible_rep`: if some intertwiner is nonzero, then `rep` is irreducible. Let $N$
  be a closed invariant subspace of `space`. The closed span of the vectors
  $\mathrm{mul}(w,v)$ with $v\in N$ is $\rho$-invariant, so it is $0$ or everything. In the
  first case $N=0$, because $\mathrm{mul}(e,v)=v$. In the second case $N^\perp=0$ by
  `inner_mul`.
* For `exists_intertwiner_rep`, assume there is a nonzero bounded intertwiner from
  $\tau$ to $\rho\circ\mathrm{left}$. Let $f:L\to K$ be a homomorphism and $D$ a nonzero
  bounded intertwiner from a representation $\xi$ of $L$ to
  $\rho\circ\mathrm{right}\circ f$. Then some nonzero bounded intertwiner goes from $\xi$ to
  $\mathrm{rep}\circ f$. The candidates are $\mathrm{mul}(w,\cdot)^*\circ D$. If all of
  them vanished, $D$ would take values orthogonal to the dense span of the images of `mul`.

## Induction over finite sets of indices

`isTensorProduct_finset` proves the following by induction over a finset $s$ of indices.
Let each $\tau_i$ be an irreducible unitary representation of $G_i$.
Let $\rho$ be an irreducible unitary representation of $\prod_{i\in s}G_i$ in which every
$\tau_i$ occurs (`FactorsOccur`). Then $\rho$ is the completed tensor product of the
$\tau_i$, $i\in s$.

* `isTensorProduct_empty`: when $s=\emptyset$ the group is trivial, so every subspace is
  invariant, and irreducibility makes $H_\rho$ the span of any unit vector $e$. The realization is the constant multilinear map with
  value $e$.
* `isTensorProduct_insert`: for $s\cup\{a\}$ with $a\notin s$, take the factor splitting
  with $\mathrm{left}$ the inclusion of $G_a$ and $\mathrm{right}$ the extension by $1$
  from $\prod_{i\in s}G_i$ (`InsertIndex.extend`). By `exists_intertwiner_rep`, every
  $\tau_i$ with $i\in s$ occurs in `rep`. `rep` is irreducible and unitary, so the
  induction hypothesis gives a tensor realization $\Psi$ of `rep`. The realization of
  $\rho$ is $y\mapsto\mathrm{mul}(y_a,\Psi(y|_s))$ (`InsertIndex.combine`). The inner
  product formula follows from `inner_mul` and the inner product formula of $\Psi$, and
  equivariance from `mul_equivariant`. For density, fix $w$. The closed subspace of those
  $v$ with $\mathrm{mul}(w,v)$ in the closed span of the new realization contains every
  $\Psi(x)$, so it is everything (`TensorRealization.eq_top_of_map_mem`). Then use
  `dense_mul`.

`isTensorProduct_of_factorsOccur` applies this to $s=$ `Finset.univ`. It transports along
the identification `fromUniv` of $\prod_{i\in\mathrm{univ}}G_i$ with $\prod_iG_i$ and the
corresponding map `univMap` on multilinear maps.

## Existence and uniqueness

* `isPrimary_comp_mulSingle`: if $\pi$ is irreducible and unitary, then its restriction to
  the $i$-th factor is primary. This is the argument in the proof of Folland's
  Theorem 7.17. Write $g=\mathrm{mulSingle}_i(g_i)\cdot g'$ with $g'$ equal to $1$ in slot
  $i$. Then $\pi(g')$ commutes with the restriction, so an operator $T$ in the centre of its
  commutant commutes with every $\pi(g)$. Schur's lemma then makes $T$ a scalar.
* `exists_isTensorProduct`: by the hypothesis on the factors, the primary restriction to
  $G_i$ has an irreducible closed invariant subspace $W_i$. Take $\tau_i$ to be the
  subrepresentation on $W_i$. The inclusion $W_i\to H_\pi$ is a nonzero intertwiner, so
  `FactorsOccur π τ` holds, and `isTensorProduct_of_factorsOccur` applies.
* `TensorRealization.closure_span_intertwiners_eq_top`: the slices of a realization $R$
  are bounded intertwiners from $\tau_i$ to the restriction of $\pi$ to $G_i$
  (`TensorRealization.slice_mem_boundedIntertwiners`). They span the same subspace as all pure tensors
  (`TensorRealization.span_slices`), so the ranges of these intertwiners span a dense
  subspace.
* `TensorRealization.exists_linearIsometryEquiv_factor`: by
  `TensorRealization.isIrreducible_factor` both $\tau_i$ and $\tau'_i$ are irreducible.
  A slice of $R'$ whose fixed vectors are all nonzero is a nonzero intertwiner from
  $\tau'_i$ to the restriction of $\pi$ (`TensorRealization.slice_injective`). The Library
  theorem `Langlands.TraceFormula.RestrictedTensor.unitary_isotypy` then gives the
  isometric equivalence.
