# Non-split rank-one Jacquet modules of genuine principal series

The module `Langlands.Covering.KazhdanPatterson.KPRankOneJacquetNonsplit` concerns a
central cover \(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\), over a
nonarchimedean local field \(F\) with \(n\ne0\) in \(F\), with the topology of a local
splitting \(D\). The cover's diagonal cocycle follows the Kazhdan–Patterson torus law
\(\sigma(\operatorname{diag}(t),\operatorname{diag}(u))=\operatorname{torusPairing}(H,c)(t,u)\).
The symbol \(H\) is skew, \(H(b,a)=H(a,b)^{-1}\), and its radical in each variable is
the group of \(n\)-th powers. Fix a simple root \(t\) with coordinates \(i<j\)
(`rootLow t`, `rootHigh t`). Write \(\widetilde M_t\) = `kpStandardLevi σ {t}` for its
covered Levi and \(\widetilde T\) = `kpStandardLevi σ ∅` for the covered torus. Write
\(s(g)=(1,g)\) for the normalized section.

## Main theorem

`kpRankOne_jacquet_not_scalar`. Let \(\tau\) be a nonzero finite-dimensional smooth
representation of \(\widetilde T\) (for the topology of \(D\)). Assume:

- a coefficient \(a\in\mu_n(F)\) acts by \(\varepsilon(a)\), for an injective
  \(\varepsilon:\mu_n(F)\to\mathbb C^\times\) (`hgen`);
- each power section \(s(\operatorname{diag}(d^n))\) acts by the scalar \(\chi(d)\),
  for a character \(\chi\) of \((F^\times)^r\) (`hχ`);
- \(\chi\) is trivial on the coroot of \(t\):
  \(\chi(\alpha^\vee_{ij}(\eta))=1\) for every \(\eta\) (`hroot`).

Let \(\eta\) be a uniformizer, given by discrete valuation \(\exp(-1)\), and let
\(d\) satisfy \(d_i/d_j=\eta\). Then \(s(\operatorname{diag}(d^n))\) does not act by a
scalar on the normalized Jacquet module
\[
  r^{t}_\varnothing\,i^{t}_\varnothing\,\tau
  =(\texttt{kpLeviJacquet}\ \varnothing\subseteq\{t\}).\mathrm{obj}\,
   ((\texttt{kpLeviInduction}\ \varnothing\subseteq\{t\}).\mathrm{obj}\,\tau).
\]
For context, not formalized here: the Jacquet module has a two-step filtration from the
closed and the open Bruhat cell, and because the root character of \(\tau\) at \(t\) is
trivial, \(s(\operatorname{diag}(d^n))\) acts on both graded pieces by the same scalar.
The theorem shows that it nevertheless does not act by a scalar on the whole Jacquet
module, so this filtration does not split as a module over that element.

## Proof

The proof instantiates `Langlands.Induction.OpenCell.exists_centralDifference_not_mem_ker`
(module `Langlands.Representation.Induction.OpenCellCentralDifference`) on the group
\(\widetilde M_t\). The data are the Borel subgroup \(P=\widetilde P_\varnothing\cap\widetilde M_t\),
the inducing representation of normalized induction, the root lift \(u\), the Weyl lift
\(w\), \(z=s(\operatorname{diag}(d^n))\) and \(z'=w z w^{-1}=s(\operatorname{diag}((d\circ(i\,j))^n))\).

1. *Jacquet module to relations.* `leviNormalizedJacquet_exists_congr` handles a scalar
   action of \(m\) on a Levi Jacquet module \(r^M_L X\). It gives \(\kappa\) with
   \(m v-\kappa v\) in the coinvariant relations of the radical for every \(v\in X\).
   This holds because \(m\) acts on the class of \(v\) as
   \(\delta^{-1/2}(m)\) times the class of \(m v\).
2. *The cell.* `kpLeviRootLift` is \(u\) as a homomorphism into \(\widetilde M_t\).
   `range_kpLeviRootLift` identifies its range with the lifted radical of the Borel
   subgroup of \(\widetilde M_t\). The proof uses `mem_kpStandardUnipotent_iff`, and
   `upperUnipotent_eq_transvection_of_mem_kpLevi` for the converse inclusion.
   `kpLeviRankOneWeyl_mul_kpLeviRootLift` restates the big cell factorization of
   `KPRankOneCell` in \(\widetilde M_t\), with the Borel factor `kpRankOneCellBorel`.
   `kpRankOne_cell_lower` and `kpRankOne_cell` show that \(\bar u(x^{-1})\) eventually lies
   in any open subgroup. They use valuation lattices (`exists_additiveLattice_subset`).
   `kpLeviRootLift_range_compactOpen` supplies the compact open subgroups of the root
   group; it transports lattices through the root coordinate `kpLeviRootCoordinate`.
3. *Moduli and scaling.* `kpRankOne_closedRestrictCharacter` computes the Haar modulus of
   the radical at a lift of \(\operatorname{diag}(e)\) as \(|e_i/e_j|\). It specializes
   `kpClosedNormalizerCharacter_relative_eq_entryProduct` through
   `entryProduct_leviRadicalEntries_singleton`. `integral_comp_mul_inv_unit` gives
   \(\int\varphi(x a^{-1})\,d\mu=|a|\int\varphi\,d\mu\) for an additive Haar measure. It is
   derived from `Langlands.AllField.HarmonicAnalysis.padicScalarHaarScaling`. With
   \(\lambda=\eta^n\), the two central scalars are \(c=|\lambda|^{1/2}\chi(d)\) and
   \(c'=|\lambda|^{-1/2}\chi(d\circ(i\,j))\). Their balance \(c'|\lambda|=c\) uses
   \(\chi(d)=\chi(d\circ(i\,j))\), which follows from `hroot` via
   `div_comp_swap_eq_kpRootDiagonal`.
4. *Test vectors.* `exists_compactOpen_trivial` and `exists_cell_testVectors` build, from
   compact double coset sections (`compactDoubleCosetSection`), functions with any
   value at \(1\) and value \(\psi(b(x))v\) at \(w u(x)\) outside a compact set.
5. *Trace.* `trace_sectionMap_kpRootDiagonal_eq_zero` is the Heisenberg vanishing: a
   section over \(\alpha^\vee_{ij}(x)\), with \(x\) not an \(n\)-th power, has trace zero.
   A diagonal section conjugates it by a nontrivial coefficient, by the commutator
   formula `sectionMap_conj_sectionMap_of_commute` and the radical hypothesis.
   `trace_kpRankOneTorusFactor` then shows, under `hgen`, `hχ` and `hroot`, that for a
   unit \(y\) the torus factor \(h(y)\) has trace \(\dim\tau\cdot\varepsilon(\zeta(1))\)
   when \(y\) is an \(n\)-th power and \(0\) otherwise. It uses
   `kpRankOneCoefficient_mul_inv_pow` for \(\zeta(\xi^n)=\zeta(1)\), and `hroot` makes
   the section over \(\alpha^\vee_{ij}(\xi^{-n})\) act trivially.
6. *Annulus.* `annulus_integral_ne_zero` takes \(B\) a valuation lattice. Then
   \(\{y : y\lambda\in B\}\) is the lattice one step \(n\) larger. Every \(n\)-th power in
   the annulus between them has the same valuation
   (`discreteValuation_eq_of_pow_mem_annulus`), and one exists
   (`exists_pow_mem_annulus`). The integrand is therefore a nonzero constant times the
   indicator of an open set. That set is nonempty, since the units' \(n\)-th powers are
   open (`isOpen_unitPowers`), so the integral is nonzero.
7. *Conclusion.* `normalizedInduction_not_scalar_of_cell` combines the open-cell criterion
   with `scalar_eq_of_mem_coinvariants_ker`. Evaluation at \(1\) kills the radical
   relations, which forces \(\kappa=c\). The criterion then contradicts the congruence
   of step 1.

The generic lemmas `inducingRepresentation_apply_unipotent` and
`inducingRepresentation_apply_levi` evaluate the inducing representation of normalized
induction on the radical and on the Levi factor.

## Provenance

This is a derived result. Mathematically it is the rank-one computation showing that
the Jacquet module of a principal series at a reducibility-free point with trivial
root character is a non-split extension of two copies of the inducing data. The
argument is the classical open-cell one: the functional
\(f\mapsto\int_F f(w\,u(x))\,dx\) on functions vanishing on the closed cell, applied to
\(z f-c f\). For genuine representations of covers its nonvanishing is checked through
the trace on \(\tau\). That trace vanishes off the centre of the covered torus, by the
Heisenberg structure of the covered torus (Kazhdan and Patterson, *Metaplectic forms*,
§0.3, printed p. 52, and §I.1, printed p. 57). On the \(n\)-th powers the root character
is trivial. The Lean proof follows the steps above.
It uses the Library results named there; it uses no intertwining operators, adjunction
or geometric lemma.
