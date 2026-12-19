# Proof: the connected fixed group of a stable Levi subgroup

`Langlands.Endoscopy.Weighted.fixedLeviCentralizer` proves exactly
`FixedLeviCentralizerStatement.{u}` from the unchanged module
[`Langlands.Endoscopy.Weighted.FixedLeviCentralizer`](FixedLeviCentralizer.md).
Take a field \(k\), a connected reductive \(k\)-group \(G\), and an automorphism
\(\alpha\) with \(\alpha^n=1\) and \(n>0\). Let `p : P ⟶ G` be a relative parabolic
subgroup and `l : L ⟶ P` a relative Levi subgroup, both preserved by \(\alpha\). Let
`i : D ⟶ G` and `iL : DL ⟶ L` be neutral representatives of the fixed groups of
\(\alpha\) and `αL`, and `f : DL ⟶ D` the map with `f ≫ i = iL ≫ l ≫ p`. Then the
theorem gives a split subtorus `a : A ⟶ D` whose centralizer functor
`torusCentralizer a` is represented by `f`.

The source is Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §4.3, p. 142, as explained in the statement's Markdown. The Lean proof
follows the route sketched there under "Expected proof". It builds an
\(\alpha\)-invariant cocharacter \(\lambda\) of \(G\) with \(Z_G(\lambda)=L\), and it
takes for \(A\) the image of \(\lambda\) in \(D\). The helper results are in the
namespace `Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof`.

## Cocharacters of a maximal split torus

- `centralizer_sum_le`: let `ν b` be finitely many cocharacters of a maximal split
  torus `i` of a connected reductive group. If they all have the same dynamic
  parabolic, then the dynamic centralizer of their sum lies in the dynamic centralizer
  of each one. By `relativeRootSignInclusions`, the dynamic parabolic of a cocharacter
  is determined by the signs of its pairings with the relative roots of `i`. Equal
  parabolics therefore give each relative root the same sign on all the `ν b`. A root
  that is nonnegative on the sum is then nonnegative on each `ν b`. Applying this to
  the sum and to its negative, and using
  `Dynamic.parabolic_inf_opposite_eq_centralizer`, gives the inclusion of
  centralizers.
- `isCentral_of_range_le_centralizer`: let `j : M ⟶ G` be a monomorphism and
  `ψ : 𝔾_m ⟶ M` a cocharacter. If `M` lies in the dynamic centralizer of `ψ ≫ j`, then
  `ψ` is central in `M`.
- `exists_cocharacter_of_isCentral`: a central cocharacter of a closed subgroup `M`
  factors through every torus `s` of `M` such that `s ≫ j` is a maximal split torus of
  the ambient group. The image theorem `IsSplitTorus.exists_factor_isSplitSubtorus'`
  makes the image of the cocharacter a central split subtorus. Then
  `IsCentralSplitTorus.exists_factor_of_isMaximalSplitTorus` factors it through `s`.

## The parabolic and the Levi as dynamic subgroups

- `isParabolicSubgroup_of_relative`: over a field, a relative parabolic subgroup of a
  connected reductive group is a parabolic subgroup.
  `IsRelativeParabolicSubgroup.isParabolicSubgroup_baseChange` applies to the
  identity of `Spec k`. The base-change isomorphism `baseChangeIdIso` and its
  naturality carry the result back to `p` through `IsParabolicSubgroup.iso_comp` and
  `IsParabolicSubgroup.comp_iso`.
- `exists_cocharacter_of_relative`: there is a cocharacter \(\psi\) of \(G\) with
  `range p = Dynamic.parabolic ψ` and `range (l ≫ p) = Dynamic.centralizer ψ`.
  `parabolicDynamic` gives \(\chi\) with `range p = Dynamic.parabolic χ`. The affine
  representatives `Dynamic.Affine.centralizerHom χ` and `Dynamic.Affine.unipotentHom χ`
  lie in \(P\). By `dynamicRelativeLevi`, their lifts to \(P\) are a relative Levi
  subgroup and a relative unipotent radical of \(P\). By `relativeLeviConjugacy`, a
  rational point \(v\) of that unipotent radical conjugates the first Levi subgroup to
  `l`. Let \(w\) be its image in \(G\), and put \(\psi=\chi\) followed by conjugation by
  \(w\). The dynamic parabolic does not change
  (`DynamicLeviConjugacy.parabolic_comp_innerIso_eq`). The centralizer is computed with
  `Dynamic.centralizer_eq_comap_of_iso`, `innerIso_hom_comp` and
  `DynamicLeviConjugacy.range_eq_of_range_comp_inv_eq`. The local lemma
  `range_comp_congr` says that composition preserves equality of ranges.

## An invariant cocharacter with centralizer \(L\)

`exists_fixed_cocharacter` produces a cocharacter \(\lambda\) of \(G\) with
\(\lambda\circ\alpha=\lambda\) (`χ ≫ α.asIso.hom = χ`) and
`Dynamic.centralizer χ = range (l ≫ p)`.

1. Put \(\nu_r=\psi\) followed by \(\alpha^r\). The ranges of `p` and `l ≫ p` are
   \(\alpha\)-stable (`comap_inv_range`). The lemmas `parabolic_comp_hom` and
   `centralizer_comp_hom` say how dynamic subgroups move under an automorphism. By
   induction on \(r\), every \(\nu_r\) has dynamic parabolic `range p` and dynamic
   centralizer `range (l ≫ p)`. Since \(\alpha^n=1\), \(\nu_r\) depends only on
   \(r \bmod n\).
2. `cocharacterMaximalSplitTorus` gives a maximal split torus `t : T ⟶ G` through
   \(\psi\). The torus is commutative, so it centralizes \(\psi\) and lifts to
   `s : T ⟶ L`.
3. Each \(\nu_r\) lies in its own dynamic centralizer (`range_le_centralizer`), hence
   in \(L\). It is central in \(L\) (`isCentral_of_range_le_centralizer`), so it is a
   cocharacter \(c_r\) of `T` (`exists_cocharacter_of_isCentral`). Put
   \(M_r=c_{r \bmod n}\) and \(\lambda=\sum_{r<n}M_r\), composed with `t`.
4. Invariance: \(M_r\) followed by \(\alpha\) is \(M_{r+1}\). By `sum_comp_shift`,
   \(\lambda\circ\alpha\) is the sum of the shifted family. This is the same sum
   because \(M_n=M_0\).
5. `centralizer_sum_le` with the common parabolic `range p` gives
   \(Z_G(\lambda)\le Z_G(\nu_0)=L\). Conversely, `le_centralizer_sum` shows that \(L\),
   which centralizes every \(\nu_r\), centralizes their sum.

## The neutral fixed groups

- `exists_lift_of_isOpenImmersion`: over a field, a homomorphism from a connected group
  scheme factors through every open subgroup. The image of an open immersion is
  closed (`FieldOpenSubgroup.isClosed_range`), so it contains the connected component
  of the identity (`IdentityComponent.range_subset_identitySet`). The factor is
  `IdentityComponent.liftHom`.
- `exists_lift_of_isConnectedFixed`: a homomorphism with connected source that is fixed
  by \(\alpha\) factors through every neutral representative of the fixed group.
  `comp_hom_eq_of_isConnectedFixed` says that such a representative is fixed by
  \(\alpha\).

## Assembly

In `fixedLeviCentralizer`, the fixed subgroup functor of \(\alpha\) has a closed
representative (`endomorphismFixedSubgroup_isClosedRepresentable` and
`IsRepresentedBy.isClosedSubgroup_of_isClosedRepresentable`). The open immersion
`D ⟶ C` has closed image, so it is a closed immersion
(`IsClosedImmersion.of_isPreimmersion`). Hence `i` is a closed immersion, and the structure morphism
of \(D\) is affine and locally of finite type.

- Since \(\mathbb G_m\) is connected, \(\lambda\) factors through \(D\) as
  \(\lambda_D\). Let `H` be the dynamic centralizer of \(\lambda_D\) in \(D\), with
  representative `Dynamic.Affine.centralizerHom`. It is connected by
  `DynamicBaseConnected.connectedSpace_centralizer`.
- \(\lambda_D\) lifts to a central cocharacter of `H`. The image theorem
  `IsSplitTorus.exists_factor_isSplitSubtorus'` gives a split subtorus
  `aH : A ⟶ H`, central in `H`, through which this lift factors. The required torus is
  `a = aH ≫ (H ⟶ D)`, which is closed as a composite of closed subgroups.
- `torusCentralizer a` equals the dynamic centralizer of \(\lambda_D\). One inclusion is
  `torusCentralizer_le_dynamicCentralizer`. The other holds because `aH` is central in
  `H` (`commute_of_mem_center`).
- `f` is a monomorphism because `iL ≫ l ≫ p` is one. The image of `DL` centralizes
  \(\lambda_D\): in \(G\) it lies in \(L=Z_G(\lambda)\), and centralizers can be tested
  after the monomorphism `i` (`mem_centralizer_of_comp`).
- Conversely, `H ⟶ D ⟶ G` lands in \(Z_G(\lambda)=L\). Its lift to \(L\) is fixed by
  `αL`. The check cancels the monomorphism `l ≫ p` (`cancel_mono_hom`), using the
  compatibilities of \(\alpha\), `αP` and `αL` and the fact that `i` is fixed by
  \(\alpha\). Since `H` is connected, the lift factors through `DL`
  (`exists_lift_of_isConnectedFixed`). Cancelling `i` shows that `H ⟶ D` factors
  through `f`. So `range f` is the dynamic centralizer of \(\lambda_D\), which is
  `torusCentralizer a`.

## Scope

The proof does not use the hypothesis that \(n\) is invertible in \(k\). The centralizer
`H` is connected by the dynamic description of centralizers of cocharacters in
connected affine groups of finite type, not by smoothness of the fixed groups. When
\(L=G\) the cocharacter \(\lambda\) may be trivial, and then \(A\) is the trivial
split torus.
