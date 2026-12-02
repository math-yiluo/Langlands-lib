# Homomorphisms between genuine principal series of covers of GL

`KPPrincipalSeriesHomStatement` states Kazhdan and Patterson,
*Metaplectic forms*, Proposition I.2.2, printed p. 61 (PDF p. 28). Let
\(\omega_1,\omega_2\) be quasicharacters of
\(\widetilde H_n\widetilde Z\) with extensions
\(\omega_1',\omega_2'\) to \(\widetilde H_*\). If \(\omega_1\) is
regular, then
\(\dim\mathrm{Hom}_G(V(\omega_1'),V(\omega_2'))\le1\),
with equality if and only if \(\omega_2={}^w\omega_1\) for some
\(w\in W\). The formal statement is made over a nonarchimedean
local field \(F\) for every cover of \(\mathrm{GL}_r(F)\) given by a
central cocycle with values in the \(n\)-th roots of unity
\(\mu_n(F)\), with \((n:F)\ne0\) and an open local splitting, not only
the Kazhdan–Patterson covers. It takes a faithful character
\(\varepsilon\) of \(\mu_n(F)\), a maximal commutative subgroup of the
torus preimage in place of \(\widetilde H_*\), and continuous
characters \(\omega_1',\omega_2'\) of it that equal \(\varepsilon\) on
\(\mu_n(F)\). This generalization is explained below. The module
states the theorem and does not prove it.

## The statement

The statement quantifies over:

- `F : Type u`: a nonarchimedean local field (`[Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`);
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F)
  (rootsOfUnity n F)`: a central normalized two-cocycle on
  \(\mathrm{GL}_r(F)\) with values in \(\mu_n(F)\), with trivial
  action, defining the cover \(\widetilde G\);
- `D : LocalSplitData (projection σ)`: a splitting `D.lift` of the
  projection over an open subgroup `D.base` of \(\mathrm{GL}_r(F)\),
  whose image is preserved locally under each conjugation (module
  `Langlands.Covering.KazhdanPatterson.LocalSplitTopology`); the cover
  carries the topology `D.topology`;
- `hn : (n : F) ≠ 0`;
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`: an injective
  character \(\mu_n(F)\to\mathbb C^\times\);
- `Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ)` with
  `hΩ : GroupTheory.IsMaximalCommutative Ω`: a maximal commutative
  subgroup of the preimage \(\widetilde H\) of the diagonal torus;
- `ω₁' ω₂' : Ω →* ℂˣ`, both continuous for the topology induced by
  `D.topology`, with `hω₁ : ∀ a, ω₁' ⟨_, hΩι a⟩ = ε.val a` and
  `hω₂ : ∀ a, ω₂' ⟨_, hΩι a⟩ = ε.val a`: both characters equal
  \(\varepsilon\) on the coefficients. Here `hΩι a` is the proof that
  the coefficient \(a\) lies in \(\Omega\): it lies in the centre of
  \(\widetilde H\) by the Library's
  `leviPreimageCoefficientInclusion_mem_center` (module
  `Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction`), and a
  maximal commutative subgroup contains the centre
  (`GroupTheory.IsMaximalCommutative.center_le`).

For \(i=1,2\), `ω_i := ω_i'.comp (Subgroup.inclusion hΩ.center_le)`
is the restriction of \(\omega_i'\) to the centre
\(Z(\widetilde H)\) (`Subgroup.center`). The hypothesis is
`IsKPRegular σ ω₁`: for every permutation \(w\ne1\) of
\(\{1,\dots,r\}\), the twist `kpWeylTwist σ hg ω₁`,
\(z\mapsto\omega_1(g^{-1}zg)\) for a lift \(g\) of the permutation
matrix of \(w\), differs from \(\omega_1\). Both are defined in the
module `Langlands.Covering.KazhdanPatterson.TorusWeylTwist`.

Let \(V_i\) be the smooth representation
`(kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω_i' hω_i).obj` of the
cover (module
`Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries`). It is
the normalized smooth induction, from the lifted upper triangular
parabolic subgroup, of the representation of \(\widetilde H\) induced
from \(\omega_i'\). The conclusion concerns the morphisms
`V₁ ⟶ V₂` in the category `SmoothRep ℂ σ.Extension` (module
`Langlands.Representation.Category.Basic`): the \(\mathbb C\)-linear
maps intertwining the two actions, a complex vector space. It has two
parts:

- `Module.rank ℂ (V₁ ⟶ V₂) ≤ 1`;
- `Module.rank ℂ (V₁ ⟶ V₂) = 1` if and only if there exist a
  permutation `w : Equiv.Perm (Fin r)`, an element `g : σ.Extension`
  and a proof
  `hg : projection σ g = GeneralLinear.permutation r F w` with
  `kpWeylTwist σ hg ω₁ = ω₂`, that is, \({}^w\omega_1=\omega_2\).

## Relation to Kazhdan and Patterson

Kazhdan and Patterson, §I.1, printed p. 57 (PDF p. 24), take a maximal
abelian subgroup \(\widetilde H_*\) of \(\widetilde H\) containing
\(\widetilde H_n\widetilde Z\), the centre of \(\widetilde H\) for
their covers. Their \(\omega\) is a quasicharacter of
\(\widetilde H_n\widetilde Z\) with \(\omega\circ i=\varepsilon\), and
\(\omega'\) a quasicharacter of \(\widetilde H_*\) extending it. Here
`Ω` is \(\widetilde H_*\), `ω_i'` is \(\omega_i'\), and `ω_i` is
\(\omega_i\), restricted to the centre \(Z(\widetilde H)\). Their
\(V(\omega')\) (printed p. 58, PDF p. 25) is constructed in the module
`GenuinePrincipalSeries` by the iterated induction of their remark on
p. 58; that module's page compares the two. The twist
\({}^w\omega\) (printed p. 59, PDF p. 26) and regularity (printed
p. 61, PDF p. 28) are compared with `kpWeylTwist` and `IsKPRegular`
on the page of `TorusWeylTwist`. In particular, the existence of
\(w\) with \({}^w\omega_1=\omega_2\) does not depend on whether
\(h^w\) is read as \(w^{-1}hw\) or \(whw^{-1}\). Their
\(\mathrm{Hom}_G\) is the space of linear maps intertwining the
actions of the cover, which is `V₁ ⟶ V₂`.

Their proof (printed p. 62, PDF p. 29) says the proposition "follows
at once from Proposition I.2.1 and [3] 1.9 (a), (b)". Here [3] is
Bernstein and Zelevinsky, *Induced representations of reductive
\(\mathfrak p\)-adic groups. I*. Their 1.9 (a) (printed p. 445,
PDF p. 6) is the exactness of the induction and Jacquet functors, and
1.9 (b) is Frobenius reciprocity, the Jacquet functor being left
adjoint to induction. Proposition I.2.1 (printed p. 61, PDF p. 28)
describes the Jacquet module \(\varphi_0(V(\omega'))\) of the
principal series along the lifted upper unipotent group. It has a
Jordan–Hölder series with factors
\(\mathrm{ind}_{w\widetilde H_*w^{-1}}^{\widetilde H}({}^w\omega'\mu)\),
\(w\in W\). When \({}^w\omega\ne\omega\) for all \(w\ne1\), it is the
direct sum of these factors. Kazhdan and Patterson derive Proposition
I.2.1 from Theorem 5.2 of Bernstein and Zelevinsky, the geometric
lemma.

The following expands that proof; it is a derived explanation, and
the module does not prove it. By Frobenius reciprocity,
\(\mathrm{Hom}(V(\omega_1'),V(\omega_2'))\) is the space of
homomorphisms from the normalized Jacquet module of \(V(\omega_1')\)
to the representation \(\pi_H(\omega_2')\) of \(\widetilde H\) induced
from \(\omega_2'\). For regular \(\omega_1\), that Jacquet module is
the direct sum over \(w\in W\) of the representations of
\(\widetilde H\) induced from \({}^w\omega_1'\) on
\(w\widetilde H_*w^{-1}\). The summand for \(w\) has central
character \({}^w\omega_1\), and these characters are pairwise
distinct. Each summand, like \(\pi_H(\omega_2')\), is irreducible, and
two such representations are isomorphic exactly when their central
characters agree: the class of the representation induced from a
character of a maximal abelian subgroup depends neither on the
extension of the central character nor on the subgroup (Kazhdan and
Patterson, §0.3, printed pp. 54–55, PDF pp. 21–22). The Library's
module `Langlands.Covering.KazhdanPatterson.TorusCoverStoneVonNeumann`
proves this for the cocycle model `TorusCover H c` of their torus
cover. By Schur's lemma, the summand for \(w\) contributes dimension
one if \({}^w\omega_1=\omega_2\) and zero otherwise, and at most one
\(w\) satisfies this.

Kazhdan and Patterson work with their covers
\(\widetilde G^{(c)}\) of \(\mathrm{GL}_r(F)\), for a local field
\(F\) with \(\mathrm{Card}(\mu_n(F))=n\) (§0.1, printed p. 38,
PDF p. 5). In the Library the Kazhdan–Patterson cover of
\(\mathrm{GL}_r(F)\) with parameter \(c\) is the instance
`σ := kpPullbackCocycle σ₀ H c` with
`D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (modules
`Langlands.Covering.KazhdanPatterson.Pullback` and
`Langlands.Covering.KazhdanPatterson.NonarchimedeanCoverTopology`)
for the following inputs. `hζ` gives a primitive \(n\)-th root of
unity in \(F\). `H` is the \(n\)-th order Hilbert symbol of \(F\) in
the convention of Kazhdan and Patterson (§0.1, printed p. 38, PDF
p. 5). `σ₀` is a cocycle on \(\mathrm{SL}_{r+1}(F)\) representing
the extension attached to that symbol (§0.1, printed pp. 38–41,
PDF pp. 5–8); in the convention of the Library's `Pullback` page, its
Steinberg symbol is the inverse of `H`. Finally `s` is a homomorphic
splitting of `σ₀` over an open subgroup `S` of
\(\mathrm{SL}_{r+1}(F)\) lifting the inclusion (`hs`). The direct
pullback along \(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\) has
parameter \(-1\) by the padding formula of printed p. 43 (PDF p. 10).
The twist \(H(\det g,\det h)^{c+1}\) built into `kpPullbackCocycle`
therefore gives parameter \(c\); this compares extension classes. If
`σ₀` and `H` are not related in this way,
`kpPullbackCocycle σ₀ H c` need not represent a Kazhdan–Patterson
cover; the page of `GenuinePrincipalSeries` gives an example.

The statement covers every central cocycle with a local splitting
because the argument above uses only the following properties. The
cover is a central extension by \(\mu_n(F)\), with \((n:F)\ne0\), made
a topological group by an open local splitting, and canonically split
over the unipotent radicals. In general the commutator of two elements of
\(\widetilde H\) depends only on their images in the commutative group
\(H\), lies in \(\mu_n(F)\) and is bimultiplicative. Hence the
preimage of \(H^n=\{h^n\}\) is central in \(\widetilde H\). Since
\((n:F)\ne0\), \(H^n\) is open and of finite index in \(H\), so a
maximal commutative \(\Omega\), which contains the centre, is open and
of finite index. The irreducibility and uniqueness statements for the
representations of \(\widetilde H\) then follow from the
Stone–von Neumann theorem for groups of Heisenberg type (module
`Langlands.Covering.KazhdanPatterson.HeisenbergStoneVonNeumann`).
Kaplan and Szpruch, *A note on the representation theory of central
extensions of reductive p-adic groups*, §3, printed p. 4369 (PDF
p. 8), observe that the geometric lemma of Bernstein and Zelevinsky
holds for topological central extensions of \(G(F)\) by finite
groups. They also note that the modulus characters involved factor
through the projection, and that conjugating a representation of a
subgroup by an element of the cover depends only on its image in
\(G\). This is a derived explanation; neither source states the
proposition for \(\mathrm{GL}_r\) with an arbitrary such cocycle.

The hypotheses fix the coefficient group, the degree and the topology,
but not the extension class. For instance the trivial cocycle, with its
tautological splitting, satisfies them. For it \(\widetilde H\) is
commutative and \(\Omega=\widetilde H\), and the statement is the
corresponding result for principal series of \(\mathrm{GL}_r(F)\).

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
  IHÉS 59 (1984), 35–142, §0.1, printed pp. 38–43 (PDF pp. 5–10),
  §0.3, printed pp. 54–55 (PDF pp. 21–22), §I.1, printed pp. 57–59 (PDF pp. 24–26), and §I.2, printed
  pp. 61–62 (PDF pp. 28–29).
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of
  reductive \(\mathfrak p\)-adic groups. I*, Ann. Sci. École Norm.
  Sup. (4) 10 (1977), 441–472, 1.9, printed p. 445 (PDF p. 6), and
  Theorem 5.2, printed pp. 459–461 (PDF pp. 20–22).
  [DOI 10.24033/asens.1333](https://doi.org/10.24033/asens.1333)
- E. Kaplan and D. Szpruch, *A note on the representation theory of
  central extensions of reductive p-adic groups*, Comm. Algebra 51
  (2023), §3, printed p. 4369 (PDF p. 8).
  [DOI 10.1080/00927872.2023.2209647](https://doi.org/10.1080/00927872.2023.2209647)
