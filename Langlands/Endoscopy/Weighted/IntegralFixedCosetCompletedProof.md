# Fixed cosets over the completed maximal unramified extension

This module proves

`integralFixedCosetCompleted_of_henselian :
  HenselianFixedCosetStatement.{u} → IntegralFixedCosetCompletedStatement.{u}`

(namespace `Langlands.Endoscopy.Weighted`): the fixed-coset assertion over the
completion $L$ of the maximal unramified extension of a local field $F$
(module `IntegralFixedCosetCompleted`) is the fixed-coset assertion over a
strictly Henselian Noetherian valuation ring (module `HenselianFixedCoset`),
applied to $R = \mathcal O_L$, $K = L$ and the base changes of the data along
$F \to L$. The module does not prove `HenselianFixedCosetStatement`.

## Mathematical content

Waldspurger states step (1) of the proof of Lemma 5.7(i) over $F^{nr}$ and its
ring of integers $\mathfrak o^{nr}$; the argument uses only that this ring is
a strictly Henselian discrete valuation ring with fraction field of
characteristic zero in which $m$ is invertible. The completion $L$ of $F^{nr}$
has the same properties, and the data of `IntegralFixedCosetCompletedStatement`
base change to data of `HenselianFixedCosetStatement` over $\mathcal O_L$.

## Proof

1. **The ring $\mathcal O_L$** (`completed_strictHenselian`, private).
   `completedValuation F` makes $\mathcal O_L$ a discrete valuation ring, hence
   a Noetherian valuation domain. `completedIntegers F` identifies it, as an
   $\mathcal O_F$-algebra, with the adic completion `Integers F` of the
   unramified integers, which is adically complete
   (`BaseChange.Unitary.integers_isAdicComplete`) and therefore a Henselian
   local ring (Mathlib's `HenselianRing` instance for complete rings); the
   Henselian property transfers along the ring isomorphism
   (`BaseChange.TameHoweFactorization.henselianLocalRing_of_ringEquiv`). The
   residue field of `Integers F` is `Residue F`, the algebraic closure of the
   residue field of $F$ (`IsAlgClosure.isAlgClosed`); the isomorphism of residue
   fields induced by the ring isomorphism makes the residue field of
   $\mathcal O_L$ algebraically closed, so separably closed. $L$ has
   characteristic zero because $F \to L$ is injective.
2. **The integer $m$.** By `isUnit_natCast_of_coprime_residueChar`, $m$ is a
   unit of $\mathcal O_F$ since it is prime to the residue characteristic; its
   image in $\mathcal O_L$ is a unit.
3. **The group and the automorphism.** $G_L$ is connected reductive
   (`IsConnectedReductive.baseChange_fieldPoint`); base change is a monoid
   homomorphism on automorphisms (`Functor.mapAut`), so $\alpha_L^m = 1$.
4. **The models.** `IntegralModel.baseChangeValued` base changes $M$ and $N$
   to $\mathcal O_L$; they stay reductive (`IsReductive.baseChange`). A
   homomorphism of models $\varphi : M \to N$ over $f$ base changes to a
   homomorphism of the base-changed models over $f_L$ (`homBaseChangeValued`,
   private; its compatibility with the generic isomorphisms is
   `IntegralModel.baseChangeGenericIso_naturality`). The base change of an
   isomorphism is an isomorphism, and that of a closed subgroup is a closed
   subgroup (`IsClosedSubgroup.baseChange`). This gives the integral
   isomorphism over $\alpha_L$ and the closed embedding $e_L : N_L \to M_L$
   over $i_L$.
5. **The fixed group** (`IsConnectedFixed.baseChange`). If $i : D \to G$ is
   the neutral component of the fixed points of $\alpha$, then $i_L$ is the
   neutral component of the fixed points of $\alpha_L$. The group $D$ is
   connected with the rational point $1$, hence geometrically connected
   (`Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_section`),
   so $D_L$ is connected (`connectedSpace_baseChange_of_geometricallyConnected`).
   The fixed subgroup functor of $\alpha_L$ is the base change of that of
   $\alpha$ (`FiniteOrderFixed.endomorphismFixedSubgroup_baseChange`), so its
   representing subgroup base changes (`SubgroupFunctor.IsRepresentedBy.baseChange`),
   and the open immersion of $D$ into it base changes to an open immersion
   (`isOpenImmersion_baseChange_map`).
6. **Conclusion.** With these data, `HenselianFixedCosetStatement` for
   $R = \mathcal O_L$ applies to every $x \in G(L)$ with
   $x^{-1}\alpha_L(x) \in M(\mathcal O_L)$ and gives $x = j_L(d)\,k$ with
   $d \in D(L)$ and $k \in M(\mathcal O_L)$, which is the conclusion of
   `IntegralFixedCosetCompletedStatement`. The hypotheses
   `WaldspurgerGroupBound F G` and $N(\mathcal O_F) = j^{-1}(M(\mathcal O_F))$
   are not used.

## Source

J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, manuscript dated 15 May 2006, source
`waldspurger-endoscopie-tordue-2006-manuscript`, proof of Lemma 5.7(i),
step (1) (pp. 65–66), which works over $F^{nr}$ and $\mathfrak o^{nr}$. The
passage to the completion $L$ and the verification that its ring of integers
is strictly Henselian are derived: they are the standard properties of the
completed maximal unramified extension, proved here from the Library's
construction of $L$.
