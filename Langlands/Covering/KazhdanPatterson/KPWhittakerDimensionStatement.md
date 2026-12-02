# The dimension of the Whittaker functionals on a genuine principal series

`KPWhittakerDimensionStatement` states Kazhdan and Patterson,
*Metaplectic forms*, Lemma I.3.2, printed p. 75 (PDF p. 42):
\(\dim \mathrm{Wh}(V(\omega'))=\mathrm{Card}(\widetilde H_*\backslash
\widetilde H)\). It is stated for every cover of
\(\mathrm{GL}_{r+1}(F)\) given by a central cocycle with values in the
\(n\)-th roots of unity and an open local splitting, not only for the
Kazhdan–Patterson covers; this generalization is explained below. The
module states the theorem and does not prove it.

## The statement

The statement quantifies over:

- `F : Type u`: a nonarchimedean local field (`[Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`);
- `r n : ℕ` and `σ : CentralTwoCocycle (GeneralLinear (r + 1) F)
  (rootsOfUnity n F)`: a central normalized two-cocycle on
  \(\mathrm{GL}_{r+1}(F)\) with values in \(\mu_n(F)\), with trivial
  action, defining the cover \(\widetilde G\);
- `D : LocalSplitData (projection σ)`: an open local splitting of the
  projection; the cover carries the topology `D.topology`;
- `hn : (n : F) ≠ 0`;
- `ε : FaithfulCoefficientCharacter (rootsOfUnity n F)`: an injective
  character \(\mu_n(F)\to\mathbb C^\times\);
- `ψ : UnitaryAdditiveCharacter F`: a continuous nontrivial unitary
  additive character;
- `Ω : Subgroup (leviPreimage (BlockShape.singletons (r + 1)) σ)` with
  `hΩ : GroupTheory.IsMaximalCommutative Ω`: a maximal commutative
  subgroup of the preimage \(\widetilde H\) of the diagonal torus;
- `ω : Ω →* ℂˣ`, continuous for the topology induced by `D.topology`,
  and `hω : ∀ a, ω ⟨_, hΩι a⟩ = ε.val a`: \(\omega\) equals
  \(\varepsilon\) on the coefficients. Here `hΩι a` is the proof that
  the coefficient \(a\) lies in \(\Omega\): it lies in the centre of
  \(\widetilde H\) by the Library's
  `leviPreimageCoefficientInclusion_mem_center` (module
  `Langlands.Covering.KazhdanPatterson.CoveredLeviCoinduction`), whose
  coefficient inclusion is `leviCoefficientInclusion` by definition
  (`leviPreimageCoefficientInclusion_eq_leviCoefficientInclusion`), and
  a maximal commutative subgroup contains the centre
  (`GroupTheory.IsMaximalCommutative.center_le`).

The conclusion is that \(\Omega\) has finite index in \(\widetilde H\)
(`Ω.FiniteIndex`) and that the space
`kpWhittakerFunctionals σ D hn ψ` of the representation of
`kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω hω` has dimension
(`Module.rank ℂ`) equal to the index `Ω.index`. The principal series,
the lifted unipotent group, the generic character and the space of
functionals are defined in the module
`Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries`; the
functionals are the linear forms \(\ell\) with
\(\ell(\pi(x)v)=\psi(\sum_{i=1}^{r}x_{i,i+1})\ell(v)\) for \(x\) in
the lifted upper unipotent group, on the representation space with no
topology.

## Relation to Kazhdan and Patterson

Kazhdan and Patterson, §I.1, printed p. 57 (PDF p. 24), take a maximal
abelian subgroup \(\widetilde H_*\) of \(\widetilde H\) containing
\(\widetilde H_n\widetilde Z\), the centre of \(\widetilde H\), so the
containment holds for every maximal commutative subgroup. Their
\(\omega'\) is a quasicharacter of \(\widetilde H_*\) whose restriction
\(\omega\) to \(\widetilde H_n\widetilde Z\) satisfies
\(\omega\circ i=\varepsilon\); here `ω` is their \(\omega'\). Their
\(V(\omega')\) (p. 58, PDF p. 25) is constructed in the module
`GenuinePrincipalSeries` by the iterated induction of their remark on
p. 58. In §I.3, printed pp. 73–74 (PDF pp. 40–41), they define
\(\mathrm{Wh}(V)\) as the space of \(\lambda\) in the algebraic dual
with \(\pi'(n)\lambda=\overline{e(n)}\,\lambda\) for the dual action
\(\langle\pi'(g)v',v\rangle=\langle v',\pi(g)^{-1}v\rangle\), where
\(e(n)=\psi_0(\sum_{1\le i<r}n_{i,i+1})\) on the lifted upper
unipotent group, their rank \(r\) being the rank \(r+1\) here. Since
\(e\) is unitary, replacing \(n\) by \(n^{-1}\) shows that this is
the condition \(\lambda(\pi(n)v)=e(n)\lambda(v)\) defining
`kpWhittakerFunctionals`; the page of `GenuinePrincipalSeries` gives
the details. Their proof refers to
Bernstein and Zelevinsky, *Induced representations of reductive
\(\mathfrak p\)-adic groups. I*, Ann. Sci. École Norm. Sup. (4) 10
(1977), Theorem 5.2, for the equivalent statement that the
\(e\)-twisted coinvariants of \(V(\omega')\), which are dual to
\(\mathrm{Wh}(V(\omega'))\), have dimension
\(\mathrm{Card}(\widetilde H_*\backslash\widetilde H)\).

Kazhdan and Patterson state the lemma for their covers
\(\widetilde G^{(c)}\) of \(\mathrm{GL}_r(F)\), for a local field
\(F\) with \(\mathrm{Card}(\mu_n(F))=n\) (§0.1, printed p. 38,
PDF p. 5). In the Library the Kazhdan–Patterson cover of
\(\mathrm{GL}_{r+1}(F)\) with parameter \(c\) is the instance
`σ := kpPullbackCocycle σ₀ H c` with
`D := nonarchimedeanKPSplitData hζ σ₀ H c S s hs` (modules
`Langlands.Covering.KazhdanPatterson.Pullback` and
`Langlands.Covering.KazhdanPatterson.NonarchimedeanCoverTopology`)
for the following inputs: `hζ` gives a primitive \(n\)-th root of
unity in \(F\); `H` is the \(n\)-th order Hilbert symbol of \(F\) in
the convention of Kazhdan and Patterson (§0.1, printed p. 38, PDF
p. 5); `σ₀` is a cocycle on \(\mathrm{SL}_{r+2}(F)\) representing
the extension attached to that symbol (§0.1, printed pp. 38–41,
PDF pp. 5–8; Steinberg symbol the inverse of `H` in the convention of
the Library's `Pullback` page); and `s` is a homomorphic splitting of
`σ₀` over an open subgroup `S` of \(\mathrm{SL}_{r+2}(F)\) lifting the
inclusion (`hs`). The direct pullback along
\(g\mapsto\operatorname{diag}(g,\det(g)^{-1})\) has parameter \(-1\)
by the padding formula of printed p. 43 (PDF p. 10), so the twist
\(H(\det g,\det h)^{c+1}\) built into `kpPullbackCocycle` gives
parameter \(c\); this compares extension classes. If `σ₀` and `H`
are not related in this way, `kpPullbackCocycle σ₀ H c` need not
represent a Kazhdan–Patterson cover; the page of
`GenuinePrincipalSeries` gives an example.

The statement is made for every central cocycle with a local
splitting because the following argument uses only that the cover is
a central extension by \(\mu_n(F)\), with \((n:F)\ne0\), made a
topological group by an open local splitting, and canonically split
over the unipotent radicals. In general the commutator of two elements of
\(\widetilde H\) depends only on their images in the commutative group
\(H\), lies in \(\mu_n(F)\) and is bimultiplicative, so the preimage of
\(H^n=\{h^n\}\) is central in \(\widetilde H\). Since \((n:F)\ne0\),
\(H^n\) is open and of finite index in \(H\), so a maximal commutative
\(\Omega\), which contains the centre, is open and of finite index. A
continuous character of the totally disconnected group \(\Omega\) is
locally constant, so the induced representation of \(\widetilde H\)
has dimension \([\widetilde H:\Omega]\), and the twisted coinvariants of
the parabolically induced representation have the same dimension, as
in Bernstein and Zelevinsky. This is a derived explanation; the module
does not prove it.

## Sources

Kazhdan and Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §0.1, printed pp. 38–43 (PDF pp. 5–10), §I.1, printed
pp. 57–58 (PDF pp. 24–25), and §I.3, printed
pp. 73–75 (PDF pp. 40–42).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
