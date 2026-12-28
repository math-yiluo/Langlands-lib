# Proof of tensor induction for the ordinary row

The theorem `rowInduction` proves `RowInductionStatement` at arbitrary
universe levels `u v w x y z a b`, the levels of the statement. It is the
tensor form of the lemma of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
section II.3.10 ("Termes $\rho_J$ et induction"), printed pp. 296–299:

$$
\rho^{\tilde G}_J(\gamma^{\tilde M},a)=
\sum_{\tilde L\in\mathcal L(\tilde R),\,J\in\mathcal J^{\tilde L}_{\tilde R}}
d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)\,\rho^{\tilde L}_J(\gamma,a)^{\tilde M}.
$$

The section begins at the foot of p. 296. The lemma is stated on p. 297 and
proved on pp. 297–299, and the Variante for a system of functions $B$ at the
end of p. 299 is the case of roots with a common denominator used here. The
lemma is applied in II.3.11, p. 299.

## Normalization

The conventions are those of `RowInductionStatement` and
`ClassInductionStatement`.

* Coroots have pairing one, $\langle\alpha_i,\check\alpha_i\rangle=1$, as on
  p. 297. The weight of a root basis is `basisWeight`: the Euclidean volume
  of the orbit vectors times the product of the signs of their pairings with
  the roots. This is $m(\underline\alpha,v_j\eta)
  \operatorname{sgn}(\underline\alpha,v_j\eta)$ of II.3.2(5) in the form (3)
  on p. 297.
* The coefficient of a complementary Levi is `descentD D.aG D.aR D.aM l`,
  the Euclidean coefficient $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$.
  `D.levis` keeps the Levis with nonzero coefficient, and `D.above l J`
  contains the classes $J'$ of `D.lower l` with $rJ'=J$.
* Roots and lattices are numerators over the same positive denominator $N$
  on both sides (`rationalClassSum`, `rationalU`). Germs are taken along
  `atOne`, the filter $\mathcal N(1)\sqcap\mathrm{ae}$ for a Haar measure on
  the torus.
* Induction $\gamma\mapsto\gamma^{\tilde M}$ is `induceAt p q O.r O.hr`. The
  map `O.transport R l J'` applies the restriction `R l`, after including
  the class space, to the first tensor factor. It applies the map on
  induction quotients that induction defines to the second factor.

## The proof

**Existence of restrictions (`LeviRootRestriction.exists_restriction`).**
For each `l ∈ D.levis`, `leviGerm` (which proves `LeviGermStatement`) gives
maps `Q` and `R l` on the germ spaces. Its second clause is the formula for
`R l` on all rational class sums. For each `J ∈ classes (D.lower l) D.n`, the
image of `rationalU F N (D.lower l) D.n J` under `R l` equals the space for
the image roots and `J.map (integralPull D.M)`. That space lies in the space
for the full upper root set `D.T` and the same lattice. These two facts are
the two clauses of `Restricts`. The formula itself only uses the first
clause.

**Weights on root bases (`sum_congr_weights`).** A class sum only involves
bases in `basesIn S n J`, which are root bases of `rootBases S n`. So two
weight functions that agree on root bases give the same class sum. This
lets the weights of the rows be replaced by the signed basis weights that
`OrbitRows.weight` and `OrbitRows.weights` prescribe on root bases.

**The ordinary coefficient on generators.** `StableRow.ordinary_basis`
unfolds `rationalRhoJ`, the linear extension (`Module.Basis.constr`) from the
orbital basis `Y.D`. The coefficient of a generator `Y.D j` is the pure
tensor of the germ of its class sum with the class of `Y.D j` in the
induction quotient. `StableRow.ordinary_support` expands an input `v` in the
basis `Y.D`. Suppose every generator in the support of `Y.D.repr v` has the
same class sum germ `g`. Then, in the full germ space (`includeGerm`), the
ordinary coefficient of `v` is `g ⊗ [v]`, by linearity of the tensor product
in its second factor.

**The scalar identity (private lemma `scalar`).** Fix a generator `O.basis i`
of the lower fibre. Let `Y.D j` be in the support of its induction. By
`OrbitRows.top` the upper row has roots `D.T` and rank `D.n`. By
`OrbitRows.weight` and `sum_congr_weights` its class sum for `J` has the
weights `basisWeight O.χ (O.ρ j)`. `OrbitRows.orbit i j` is the
`OrbitProjection` hypothesis for this pair of orbits. So the
common-denominator part of `classInduction` (which proves
`ClassInductionStatement`) applies. Near one, the upper class sum equals

$$
\sum_{L\in D.\mathrm{levis}}\ \sum_{J'\in D.\mathrm{above}\,L\,J}
d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)\,
\mathrm{classSum}^{L}_{J'}(\mathrm{basisWeight}\,\psi\,\tau_i)
\circ\mathrm{torusMap}\,D.M .
$$

An equality on a neighbourhood of one is an equality of germs along
`atOne`, since `atOne` is finer than $\mathcal N(1)$ (`mem_inf_of_left`).
The sum over the finite set `D.levis` is rewritten as a sum over its
elements (`Finset.sum_attach`), and `germ` is linear. The right side depends
on `i` alone, not on `j`. This is the equality
$u_{\underline\alpha}(a)=u_{\underline\beta}(a)$ and the regrouping at the
top of p. 299, which are carried out inside `classInduction`. Hence
`ordinary_support` applies to the induced generator with this common germ.

**The lower side (private lemma `lower_basis`).** For each `l`,
`OrbitRows.weights i l` gives an index `k` with `(X l).D k = O.basis i` and
with weights `basisWeight O.ψ (O.τ i)` on root bases. By `OrbitRows.lower`
the row `X l` has roots `D.lower l` and rank `D.n`. By `ordinary_basis` its
ordinary coefficient for `J'` at this generator is the pure tensor of the
germ of the rational class sum with the class of `O.basis i`. On this pure
tensor `O.transport R l J'` applies the class sum formula of `Restricts`
to the first factor, giving the germ of the class sum composed with
`torusMap D.M`. On the second factor it gives the class of the induced
generator in the upper quotient, by the definition of `Submodule.mapQ`.

**Conclusion (`OrbitRows.ordinary_induction`).** For a generator
`O.basis i`, the left side is the scalar identity tensored with the class
of the induced generator. Distributing the tensor product over the sums and
scalars (`TensorProduct.sum_tmul`, `TensorProduct.smul_tmul'`) and using
`lower_basis` for each term gives the right side. Both sides are linear in
the geometric input, because `includeGerm`, `StableRow.ordinary`,
`induceAt` and `O.transport R l J'` are linear maps. Induction on the span of
the basis `O.basis` (`Submodule.span_induction`) then proves the formula for
every `γ`. `rowInduction` combines this with the existence of restrictions.

The argument follows the reduction in the source's proof: first to one
orbital generator by linearity, then to the scalar calculation of
pp. 297–299. In the Library that calculation is `classInduction`, and the
geometric facts used in it are the fields of `OrbitRows`.

## Dependencies

The module imports `LeviGermProof` for `leviGerm` and `ClassInductionProof`
for `classInduction`. The definitions `includeGerm`, `StableRow.ordinary`,
`OrbitRows`, `LeviRootRestriction.Restricts` and `OrbitRows.transport` are
those of the module `RowInduction`.
