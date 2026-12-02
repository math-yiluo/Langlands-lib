# Cuspidal support of genuine irreducible representations of covers of GL

Module `Langlands.Covering.KazhdanPatterson.KPCuspidalSupportStatement`,
namespace `Langlands.KazhdanPatterson`. Statement
`KPCuspidalSupportStatement.{u} : Prop`; nothing is proved here.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Proposition 5.6, printed p. 1070 (PDF p. 30). For a
genuine irreducible representation \(\pi\in\mathrm{Irr}_\epsilon(\widetilde G_r)\)
it asserts that there is a cuspidal pair \((G_\beta,\rho)\), unique up
to association, such that \(\pi\) is a subrepresentation of
\(i_{\beta,(r)}(\rho)\), and that for two cuspidal pairs
\((G_\beta,\rho)\) and \((G_{\beta'},\rho')\) the following are
equivalent:

1. \((G_\beta,\rho)\) and \((G_{\beta'},\rho')\) are associated;
2. \(\mathrm{JH}(i_{\beta,(r)}(\rho))=\mathrm{JH}(i_{\beta',(r)}(\rho'))\);
3. \(\mathrm{JH}(i_{\beta,(r)}(\rho))\cap\mathrm{JH}(i_{\beta',(r)}(\rho'))\ne\emptyset\);
4. \(\mathrm{Hom}_{\widetilde G_r}(i_{\beta,(r)}(\rho),i_{\beta',(r)}(\rho'))\ne0\).

Here \(i_{\beta,(r)}=i_\beta\) is normalized parabolic induction from the
standard parabolic subgroup \(\widetilde P_\beta=\widetilde G_\beta\ltimes U_\beta\)
(§5.1, printed p. 1067, PDF p. 27), and \(\mathrm{JH}(\pi)\) is the
Jordan–Hölder series of a representation of finite length, as a multiset
(§2, printed p. 1044, PDF p. 4). Cuspidal pairs and their association
are defined just before the proposition; the module
`Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport` formalizes
them. Kaplan, Lapid and Zou state the proposition "as in the linear case"
with a reference to Bernstein and Zelevinsky, *Induced representations
of reductive p-adic groups. I*, §2: there Theorem 2.5 (printed p. 447,
PDF p. 8) embeds every irreducible representation into a representation
induced from a cuspidal one, and Theorem 2.9 (a) (printed p. 448,
PDF p. 9) is the list of equivalences.

This is a **derived** formulation: it generalizes the cover (see
"Generality") and states condition 3 as a common irreducible
subquotient (see "Correspondence with the source").

## Statement

`KPCuspidalSupportStatement.{u}` quantifies over

- `F : Type u` with `[Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]`, a nonarchimedean local field;
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`, the cover \(\widetilde G=\)`σ.Extension` of
  \(\mathrm{GL}_r(F)\);
- `D : LocalSplitData (projection σ)`, an open local splitting, whose
  topology `D.topology` it installs on `σ.Extension`;
- `hn : (n : F) ≠ 0`;
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`, an injective
  character of the coefficients.

It asserts the conjunction of two statements. Write
\(I_B(\rho)\) for `((kpNormalizedInduction σ D hn ε B).obj ρ).obj`.

**Existence and uniqueness.** For every
`π : KPGenuineSmoothRep.{u, u} σ D.topology ε` with
`π.obj.IsIrreducible` there are `B : BlockShape r` and
`ρ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B` with

- `ρ.obj.IsIrreducible`,
- `IsKPLeviQuasicuspidal σ D hn B ρ.obj.representation`,
- `SmoothRep.IsSubrepresentation π.obj` \(I_B(\rho)\), that is, an
  injective intertwiner from `π.obj` to \(I_B(\rho)\), and
- for every `C : BlockShape r` and every
  `ρ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C` that is
  irreducible, satisfies `IsKPLeviQuasicuspidal σ D hn C
  ρ'.obj.representation` and has
  `SmoothRep.IsSubrepresentation π.obj` \(I_C(\rho')\), the relation
  `KPCuspidalDataAssociated σ D B C ρ.obj ρ'.obj` holds.

**Equivalences.** For all `B C : BlockShape r`,
`ρ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B` and
`ρ' : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε C` that are both
irreducible and satisfy `IsKPLeviQuasicuspidal`, the list
`List.TFAE` holds for

1. `KPCuspidalDataAssociated σ D B C ρ.obj ρ'.obj`;
2. `HaveSameJordanHolderFactors (SmoothRep.toRep.obj` \(I_B(\rho)\)`)
   (SmoothRep.toRep.obj` \(I_C(\rho')\)`)`;
3. there is `τ : SmoothRep.{0, u, u} ℂ σ.Extension` with
   `τ.IsIrreducible`, `SmoothRep.IsSubquotient τ` \(I_B(\rho)\) and
   `SmoothRep.IsSubquotient τ` \(I_C(\rho')\);
4. there are an intertwiner `f :` \(I_B(\rho)\) `⟶` \(I_C(\rho')\) and a
   vector `x` with `SmoothRep.hom f x ≠ 0`.

All representation carriers, of `π`, `ρ`, `ρ'`, `τ` and the induced
representations, lie in `Type u`, the universe of `F`.

## Interfaces

- `KPGenuineSmoothRep σ D.topology ε` and `KPGenuineLeviSmoothRep σ
  D.topology ε B` (module `Langlands.Covering.KazhdanPatterson.GenuineSmooth`)
  are the full subcategories of smooth complex representations of the
  cover and of the covered Levi `leviPreimage B σ` on which every
  coefficient \(a\in\mu_n(F)\) acts by \(\epsilon(a)\). These are the
  genuine representations of Kaplan, Lapid and Zou, who fix a faithful
  character \(\epsilon\) of \(\mu_n\) and call a representation genuine
  when \(\mu_n\) acts by \(\epsilon\) (printed p. 1063, PDF p. 23);
  the irreducible objects form their \(\mathrm{Irr}_\epsilon\).
- `kpNormalizedInduction σ D hn ε B` (module
  `Langlands.Covering.KazhdanPatterson.GenuineParabolicFunctors`) is the
  normalized smooth induction from the covered standard parabolic
  `kpParabolicTriple σ D hn B`, whose Levi part is `leviPreimage B σ`
  and whose radical is the canonical lift of the unipotent radical of
  shape `B`. It is \(i_\beta=i_{\beta,(r)}\). It raises the carrier
  universe from that of `ρ` to its maximum with that of `F`, which here
  is again `u`.
- `IsKPLeviQuasicuspidal` and `KPCuspidalDataAssociated` are defined in
  `Langlands.Covering.KazhdanPatterson.GenuineCuspidalSupport`: the
  vanishing of the coinvariants of every proper lifted radical
  \(U_{\gamma,\beta}\), and association by a lift of a permutation
  matrix conjugating the covered Levis together with an isomorphism
  \({}^w\rho\simeq\rho'\).
- `HaveSameJordanHolderFactors` (module
  `Langlands.Representation.Filtration.ObjectDefinitions`) asserts
  composition series of the two representations of the same length
  whose graded quotients are isomorphic after a permutation: equal
  Jordan–Hölder factors with multiplicities. It is applied to the
  underlying representations `SmoothRep.toRep.obj`.
- `SmoothRep.IsSubrepresentation`, `SmoothRep.IsSubquotient` (module
  `Langlands.Representation.Category.Subquotients`) and
  `SmoothRep.IsIrreducible` are the Library's predicates; `SmoothRep.hom
  f` is the underlying linear map of an intertwiner.

## Correspondence with the source

- **Cuspidal pairs.** Kaplan, Lapid and Zou define cuspidality of a
  genuine representation of \(\widetilde G_\beta\) by the vanishing of
  all its proper Jacquet modules (§5.4, printed p. 1070, PDF p. 30), and
  a cuspidal pair consists of a standard Levi subgroup and an
  irreducible cuspidal representation. The statement takes for \(\rho\)
  a genuine representation that is irreducible and satisfies
  `IsKPLeviQuasicuspidal`, which is this Jacquet-module condition.
- **Subrepresentation.** "\(\pi\) is a subrepresentation of
  \(i_{\beta,(r)}(\rho)\)" is an injective intertwiner, and uniqueness up
  to association is the final clause of the first statement.
- **Condition 3.** A common element of the two Jordan–Hölder series is
  stated as a common irreducible subquotient `τ`. For representations
  of finite length the two agree by the Jordan–Hölder theorem.
- **Finite length.** `KPCuspidalDataAssociated σ D B B ρ.obj ρ.obj`
  holds with the identity permutation (`permutation r F` is a
  homomorphism, so it sends the identity to `1`), `g = 1`, and the
  isomorphism given by the identity linear map, since conjugation by
  `1` fixes every element; no Lean lemma here records this.
  Applied to the pair \((\rho,\rho)\), the equivalence of
  conditions 1 and 2 therefore provides a composition series of
  \(I_B(\rho)\). So the statement includes that the representation
  induced from an irreducible quasicuspidal genuine representation has
  finite length, which condition 2 of the source presupposes. For finite
  central covers this finiteness is Theorem 3.7 of Kaplan and Szpruch
  (see "Generality"); in the linear case it is Bernstein and Zelevinsky,
  Theorem 2.8 (printed pp. 447–448, PDF pp. 8–9).
- **Not stated.** The description of the association classes after the
  proposition, by multisets of weak equivalence classes of cuspidal
  representations and compatible central characters, and the cuspidal
  support \(\mathrm{Cusp}(\pi)\) (printed pp. 1070–1071,
  PDF pp. 30–31) are not part of the statement, nor is the bound
  \(\dim\mathrm{Hom}\le|W(\rho,\rho')/W_M|\) of Bernstein and
  Zelevinsky, Theorem 2.9 (b).

## Generality

Kaplan, Lapid and Zou take \(F\) non-archimedean with
\(\mathrm{Card}(\mu_n(F))=n\), and the cover \(\widetilde G_r\) defined
by their cocycle \(\sigma^{(c)}\) (§4.1, printed p. 1061, PDF p. 21).
The statement takes any central cocycle `σ` with values in
`rootsOfUnity n F`, any open local splitting `D` and `hn`. With
`D.topology` the cover is a topological group in which the splitting
`D.lift` of the open subgroup `D.base` is an open embedding
(`LocalSplitData.isOpenEmbedding_lift`), so it is a topological central
extension of \(\mathrm{GL}_r(F)\) by the finite group \(\mu_n(F)\), and
`hn` says that the characteristic of \(F\) does not divide \(n\), hence
does not divide the order of \(\mu_n(F)\).

The generalization rests on the following. Kaplan, Lapid and Zou note
that the basic ingredients of the representation theory of p-adic
groups continue to hold for covering groups (printed p. 1060, PDF
p. 20), citing W.-W. Li and Kaplan–Szpruch. Kaplan and Szpruch, *A note
on the representation theory of central extensions of reductive p-adic
groups*, work with an arbitrary topological central extension of
\(G(F)\) by a finite abelian group \(C\), for a connected reductive
group \(G\) (§2, printed p. 4364, PDF p. 3). Unipotent radicals of
parabolic subgroups have unique equivariant lifts when the
characteristic of \(F\) does not divide the order of \(C\) (printed
p. 4365, PDF p. 4). Every irreducible representation embeds into a
representation induced from a supercuspidal one (printed p. 4364,
PDF p. 3, and §3, printed p. 4368, PDF p. 7). Theorems 2.8 and 2.9 of
Bernstein and Zelevinsky hold for such extensions, by the geometric
lemma (§3, printed p. 4369, PDF p. 8). Their "supercuspidal" is
defined by the vanishing of Jacquet modules, as the "cuspidal" of
Kaplan, Lapid and Zou. Neither source states the proposition for
\(\mathrm{GL}_r\) with an arbitrary such cocycle in exactly this form.

The hypotheses fix the coefficient group, the degree and the topology,
but not the extension class. For instance the trivial cocycle, with its
tautological splitting, satisfies them; for it the cover is
\(\mathrm{GL}_r(F)\times\mu_n(F)\), and the statement is the theorem of
Bernstein and Zelevinsky for \(\mathrm{GL}_r(F)\).

Kaplan, Lapid and Zou build \(\sigma^{(c)}\) from the pullback
\(\sigma^{(0)}\) along \(g\mapsto\operatorname{diag}(\det(g)^{-1},g)\)
of the cocycle of \(\mathrm{SL}_{r+1}(F)\) whose Steinberg symbol is
\((\cdot,\cdot)_n^{-1}\), multiplied by
\((\det g_1,\det g_2)_n^{c}\), and they state that these are the
cocycles considered by Kazhdan and Patterson. This page does not
compare the parameter \(c\) of the two papers. Since the statement
quantifies over all cocycles, every Kazhdan–Patterson cover is an
instance. In the Library's construction, the cover of
\(\mathrm{GL}_r(F)\) with Kazhdan–Patterson parameter \(c\)
(Kazhdan and Patterson, *Metaplectic forms*, §0.1, printed pp. 38–43,
PDF pp. 5–10) comes from these inputs:

- `[NeZero n]` and `hζ : (primitiveRoots n F).Nonempty`: a primitive
  \(n\)-th root of unity in \(F\), equivalently
  \(\mathrm{Card}(\mu_n(F))=n\). The hypothesis `hn` then holds.
- `H : Fˣ →* Fˣ →* rootsOfUnity n F`: the \(n\)-th order Hilbert symbol
  of \(F\) in the convention of Kazhdan and Patterson (§0.1, printed
  p. 38, PDF p. 5).
- `σ₀ : CentralTwoCocycle (Matrix.SpecialLinearGroup (Fin (r + 1)) F)
  (rootsOfUnity n F)`: a cocycle representing the extension of
  \(\mathrm{SL}_{r+1}(F)\) attached to that symbol, the case \(r+1\) of
  the construction of §0.1, printed pp. 38–41 (PDF pp. 5–8). In the
  Steinberg convention of the Library's
  `Langlands.Covering.KazhdanPatterson.Pullback` page this is the
  special-linear extension whose Steinberg symbol is the inverse of
  `H`.
- `σ := kpPullbackCocycle σ₀ H c` (module
  `Langlands.Covering.KazhdanPatterson.Pullback`): the pullback of `σ₀`
  along \(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\), multiplied by
  \(H(\det g,\det h)^{c+1}\). By the padding formula of printed p. 43
  (PDF p. 10), the pullback with one appended inverse determinant has
  parameter \(-1\); since the twisted extensions of printed p. 41
  (PDF p. 8) multiply the cocycle by \((\det g_1,\det g_2)^c\), the
  exponent \(c+1\) gives the cover with parameter \(c\). This is a
  comparison of extension classes, as on the Library's
  `Langlands.Covering.KazhdanPatterson.AdelicKPPullback` page.
- `D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (module
  `Langlands.Covering.KazhdanPatterson.NonarchimedeanCoverTopology`),
  where `s : S →* σ₀.Extension` is a homomorphic splitting of `σ₀` over
  an open subgroup `S` of \(\mathrm{SL}_{r+1}(F)\) and
  `hs : ∀ u : S, (s u).right = u.val` says that it lifts the inclusion.
  Such an open splitting exists by Proposition 0.1.2, printed p. 42
  (PDF p. 9); the topology of printed pp. 42–43 is the one it defines.

If `σ₀` and `H` are not related in this way, the cocycle
`kpPullbackCocycle σ₀ H c` need not represent a Kazhdan–Patterson cover.

## Related Library statements

The linear counterpart of the equivalences, for arbitrary parabolics of
a connected reductive group and following Renard, is
`LeviSupercuspidalInductionAssociationStatement` (module
`Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement`),
whose conditions are encoded in the same way: an intertwiner with a
nonzero value, `HaveSameJordanHolderFactors` of the underlying
representations, and a common irreducible subquotient.

## Remaining obligations

The proof is a separate obligation. The route of Bernstein and
Zelevinsky, §2.11–2.16 (printed pp. 448–450, PDF pp. 9–11), uses
exactness and adjunction of the parabolic functors, the embedding
theorem 2.5, the fact that a cuspidal Jordan–Hölder constituent of an
admissible representation is also a subrepresentation and a quotient
(2.4 (b)), and the geometric lemma (their Theorem 5.2 and
Lemma 2.12, with Corollary 2.13); for finite
central covers Kaplan and Szpruch (§3, printed pp. 4368–4369,
PDF pp. 7–8) indicate the needed adaptations.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over
  a non-archimedean local field*, Represent. Theory 27 (2023),
  1041–1087, §2, printed p. 1044 (PDF p. 4), §4, printed
  pp. 1060–1063 (PDF pp. 20–23), §5.1, printed p. 1067 (PDF p. 27),
  and §5.4, Proposition 5.6, printed pp. 1070–1071 (PDF pp. 30–31).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive p-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10
  (1977), 441–472, §2, printed pp. 446–450 (PDF pp. 7–11).
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), 4363–4371, §§2–3, printed pp. 4364–4369 (PDF pp. 3–8).
  [DOI 10.1080/00927872.2023.2209647](https://doi.org/10.1080/00927872.2023.2209647)
- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), §0.1, printed pp. 38–43 (PDF pp. 5–10).
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
