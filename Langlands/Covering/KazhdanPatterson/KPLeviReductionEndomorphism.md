# Reduction of endomorphisms of torus induction to a standard Levi

The module `Langlands.Covering.KazhdanPatterson.KPLeviReductionEndomorphism` concerns a central
cover \(\widetilde G\) of \(\mathrm{GL}_r(F)\) by \(\mu_n(F)\). Here \(F\) is a nonarchimedean
local field with \(n\ne0\) in \(F\), and \(\widetilde G\) carries the topology of a local
splitting \(D\). The torus law is the Kazhdan–Patterson law
\(\sigma(\operatorname{diag}t,\operatorname{diag}u)=\operatorname{torusPairing}(H,c)(t,u)\).
As in the module `KPBlockCaseEndomorphism`, \(\widetilde M_I\) is the covered standard Levi,
\(i^K_I\) is `kpLeviInduction`, \(r^K_I\) is `kpLeviJacquet`, and \(s(g)\) is the normalized
section.

## Main theorem

`kpLeviReduction_rank_le_one`. Let \(L\) be a set of simple roots and \(\tau\) a smooth
representation of the covered torus \(\widetilde M_\varnothing\). Suppose
\(s(\operatorname{diag}(d^n))\) acts on \(\tau\) by \(\chi(d)\), for a character \(\chi\) of
\((F^\times)^r\). Suppose also that every permutation \(w\) with \(\chi(d\circ w)=\chi(d)\) for
all \(d\) preserves the blocks of \(L\). If the intertwiners
\(i^L_\varnothing\tau\to i^L_\varnothing\tau\) form a space of rank at most one, then so do the
intertwiners \(i^G_\varnothing\tau\to i^G_\varnothing\tau\). Here \(G=\widetilde M_{\Delta}\) is
the covered standard Levi of all simple roots.

### Proof

1. Induction in stages (`kpLeviParabolicStages`) and Frobenius reciprocity
   (`kpLeviInductionHomEquiv`) identify the endomorphisms of \(i^G_\varnothing\tau\) with the
   intertwiners \(r^G_L i^G_\varnothing\tau\to S\), where \(S=i^L_\varnothing\tau\).
2. The Library's geometric lemma `kpLeviGeometricLemma`, for the inducing set \(\varnothing\),
   the Jacquet set \(L\) and all simple roots, gives a filtration of
   \(r^G_L i^G_\varnothing\tau\). Its graded pieces are indexed bijectively by
   `KPLeviMinimalReps ∅ L univ`, the minimal representatives \(u\) of \(W_L\backslash W\),
   that is, the permutations whose inverses are increasing on each \(L\)-block. The piece of
   \(u\) is
   \(i^L_{J_u}\bigl({}^{g}(r^{\varnothing}_{I_u}\tau)\bigr)\) for a lift \(g\) of the
   permutation matrix of \(u\), with \(I_u\subseteq\varnothing\) and \(J_u\subseteq L\).
   Hence \(I_u=\varnothing\). Moreover \(J_u=\varnothing\): its covered Levi is conjugate to
   the covered torus, which a lift of a permutation matrix normalizes
   (`mem_kpStandardLevi_empty_of_conj`). A covered Levi inside the covered torus has no
   simple roots (`eq_empty_of_kpStandardLevi_le_empty`): otherwise it contains the section of
   an elementary matrix. `kpLeviJacquetSelfIso` removes \(r^\varnothing_\varnothing\), so
   the piece is \(i^L_\varnothing({}^{g}\tau)\).
3. For \(u=1\), the lift \(g\) lies in the kernel of the projection, hence in the centre, and
   \({}^{g}\tau\cong\tau\) (`conjugationFunctorCentralIso`). The intertwiners from this piece to
   \(S\) have rank at most one by hypothesis.
4. For \(u\ne1\), `kpLeviInduction_rank_hom_eq_zero` shows that the piece admits no nonzero
   intertwiner to \(S\). On \({}^{g}\tau\) the power section \(s(\operatorname{diag}(d^n))\)
   acts by \(\chi(d\circ u)\) (`conjugationFunctor_sectionMap_pow_apply`, from
   `conj_sectionMap_diagonalUnits_pow`). If \(\chi(d\circ v\circ u)=\chi(d)\) for all \(d\) and
   some \(v\in W_L\), then \(vu\in W_L\) by hypothesis, so \(u\in W_L\). A minimal
   representative in \(W_L\) is the identity
   (`eq_one_of_isMinimalRepresentative_of_mem_blockWeyl`). So no \(W_L\)-translate of the
   character of \({}^{g}\tau\) equals \(\chi\).
5. By left exactness (`ObjectRepFiltration.rank_intertwiningMap_le_sum`), the rank is at most
   the number of pieces with \(u=1\), which is at most one.

## Supporting declarations

- `kpLeviInduction_rank_hom_eq_zero`: let \(\rho\) and \(\tau\) be representations of the
  covered torus on which the power sections act by characters \(\chi_1\) and \(\chi_2\).
  Assume that for every \(v\in W_L\) some \(d\) has \(\chi_1(d\circ v)\ne\chi_2(d)\). Then the
  intertwiners \(i^L_\varnothing\rho\to i^L_\varnothing\tau\) have rank zero. Frobenius
  reciprocity reduces this to \(r^L_\varnothing i^L_\varnothing\rho\to\tau\). The geometric
  lemma, for the inducing and Jacquet sets \(\varnothing\) inside \(L\), gives pieces
  \({}^{g}\rho\) for lifts \(g\) of \(v\in W_L\). On such a piece some power section acts by a
  scalar different from its scalar on \(\tau\) (`intertwiningMap_eq_zero_of_scalar_ne`).
- `kpLeviInductionSelfIso`, `kpLeviJacquetSelfIso`: \(i^I_I\) and \(r^I_I\) are the
  identity. They come from the Library's `leviFullInductionIso` and `leviFullJacquetIso`
  followed by `conjugationFunctorOneIso`.
- `conjugationFunctorCentralIso`: conjugation by a central element is the identity.
- `eq_one_of_isMinimalRepresentative_of_mem_blockWeyl`: a permutation that is a minimal
  representative for the blocks of \(L\) and preserves these blocks is the identity. Its
  inverse is increasing on each block (`IsMinimalRepresentative.inv_lt_of_lt`) and maps each
  block to itself, so by well-founded induction it fixes every point.

## Provenance

This is the reduction of the commuting algebra of a principal series to the Levi subgroup
determined by the stabilizer of its inducing character. It follows the
Bernstein–Zelevinsky geometric lemma, and it is derived from the Library's
`kpLeviGeometricLemma`, induction in stages, Frobenius reciprocity and endpoint
isomorphisms.
