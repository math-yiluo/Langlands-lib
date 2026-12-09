# Basic data and fine basic data

Module `Langlands.Representation.RealReductive.BasicRepresentation`, namespace
`Langlands.RealReductive`. It defines the inducing data `(P, δ, ν)` of the basic
representations `π_{δ,ν}`: a cuspidal parabolic pair `P`, a representation `δ` of the zero Levi
group `M` that is an irreducible discrete series or a unitary nondegenerate limit of discrete
series, and an arbitrary `ν ∈ 𝔞_ℂ^*`. It also defines the finer data in which the limit is
nondegenerate in the sense of Knapp–Zuckerman. These are the predicates `IsBasicData P δ ν`
and `IsFineBasicData P δ ν` of the item D7.2 of the design note
`notes/representation/real-reductive-groups-design.md` (work package WP7). The module does not
define the induced representation `basicRepresentation P δ ν` of that item.

Notation. `R : RealReductiveGroup 𝔸 G` is a linear real reductive group with maximal compact
subgroup `K = R.maximalCompact` and `⁰G = R.zeroGroup` (module `…RealReductive.SplitComponent`).
`P : ParabolicPair R` is a parabolic pair with split component `𝔞 = P.splitPart` and complex
dual `𝔞_ℂ^* = P.ComplexDual`. `M = P.zeroLeviSubgroup` is the group `M` of the Langlands
decomposition `P = M A N` (module `…RealReductive.Parabolic`), and
`P.zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup` is its structure of a linear real
reductive group (module `…RealReductive.LeviGroup`). The module uses

- from `…RealReductive.Representation`: Hilbert representations, `IsIrreducible` (topological
  irreducibility), `IsUnitary` (every operator preserves the given inner product) and
  `IsAdmissibleLC` (finite multiplicities of the continuous finite-dimensional representations
  of a subgroup);
- from `…RealReductive.Tempered`: `IsDiscreteSeries R δ μ`, unitarity on `⁰G` together with
  square-integrable coefficients on `⁰G` for the measure `μ`;
- from `…RealReductive.Levi`: `P.IsCuspidal`, the existence of a Cartan subalgebra of the Lie
  algebra `𝔪` of `M` contained in `𝔨`;
- from `…RealReductive.LimitOfDiscreteSeries`: `IsNondegenerateLimit` and `IsFineLimit`.

## Irreducible discrete series

For a real reductive group `R_H : RealReductiveGroup 𝔸 H` and a Hilbert representation `δ` of
`H`, `R_H.IsIrreducibleDiscreteSeries δ` holds when

1. `δ` is topologically irreducible (`IsIrreducible`);
2. `δ` is admissible for the maximal compact subgroup of `H`
   (`IsAdmissibleLC δ.action R_H.maximalCompact`);
3. for some measurable structure on `⁰H = R_H.zeroGroup` that is its Borel structure, and some
   Haar measure `μ` on `⁰H`, `IsDiscreteSeries R_H δ μ` holds.

Haar measures of `⁰H` are proportional, so in condition 3 the choice of the Haar measure does
not matter. The predicate is the first branch of the basic data of D7.2. It adds
irreducibility and admissibility to the discrete series predicate of the module
`…RealReductive.Tempered`. That predicate alone admits reducible representations (not proved
here): for `H = U(1)` the left regular representation on `L²(U(1))` is admissible, unitary and
has bounded coefficients, hence square-integrable ones for the finite Haar measure, but it is an
infinite sum of distinct characters.

## Basic data

For a parabolic pair `P`, a Hilbert representation `δ` of `M = P.zeroLeviSubgroup` and
`ν : P.ComplexDual`, `P.IsBasicData δ ν` holds when

1. `P` is cuspidal (`P.IsCuspidal`), and
2. either `δ` is an irreducible discrete series of `M`
   (`P.zeroLevi.IsIrreducibleDiscreteSeries δ`), or `δ` is a nondegenerate limit of discrete
   series of `M` (`P.zeroLevi.IsNondegenerateLimit δ`) and unitary on `M` in its given norm
   (`δ.IsUnitary`).

The parameter `ν` is arbitrary: the predicate does not depend on it. It is an argument so that
the data `(P, δ, ν)` of the basic representation `π_{δ,ν}` are named together.

In the first branch `δ` is unitary on `⁰M = P.zeroLevi.zeroGroup`, the subgroup of `M` cut out
by `χ(m)² = 1` for the continuous homomorphisms `χ : M → ℝˣ`; the module neither uses nor
proves that this subgroup is all of `M`. In the second branch unitarity on all of `M` is
required separately. `IsNondegenerateLimit` constrains `δ` only through the Harish-Chandra
modules of its restriction to the identity component `M⁰`. An irreducible representation of `M`
can satisfy it without being unitary for `M`, even when its restriction to `M⁰` is an
orthogonal sum of unitary limits; the example below shows this.

The nondegeneracy of the second branch is Knapp's condition of Theorem 12.26 (b) (no simple
compact root is orthogonal to `λ`), which is weaker than Knapp–Zuckerman's condition used for
the fine data below.

## Fine basic data

`P.IsFineBasicData δ ν` holds when `P.IsBasicData δ ν` holds and moreover `δ` is an irreducible
discrete series of `M` or a fine nondegenerate limit of discrete series of `M`
(`P.zeroLevi.IsFineLimit δ`): for one constituent of `δ|_{M⁰}` with data `(𝔥, λ, Δ⁺)`, no root
`α` with `⟨λ, α⟩ = 0` has its reflection realized by an element of `M`. This is the
nondegeneracy of Knapp–Zuckerman 1982, Part II, §12, printed p. 473. Clozel and Delorme (1990,
printed p. 194) fix a cuspidal parabolic subgroup `P = M A N` and write `M^` for the irreducible
unitary representations of `M` that are nondegenerate limits of discrete series in the sense of
Knapp–Zuckerman §12. For `δ ∈ M^` and `ν` in the complexified dual of `𝔞`, they call the
representation induced from `δ ⊗ e^ν ⊗ 1` *basic*. The fine data are the data of these basic
representations. Discrete series are included in the fine data directly, without passing
through `IsFineLimit`.

## Example: unitarity is not automatic (not proved here)

Let `M = SL₂(ℝ) × {g ∈ GL₂(ℝ) : (det g)² = 1}` and `δ = D₁⁺ ⊗ Ind(D₂⁺)`, where `D₁⁺` is a
limit of discrete series and `D₂^±` are discrete series of `SL₂(ℝ)` (Knapp 1986, §II.5, items
(1) and (4), printed pp. 35–36), and the induction is across the index-two inclusion of `SL₂(ℝ)` in the second
factor. The restriction of `δ` to `M⁰` is the orthogonal sum of `D₁⁺ ⊗ D₂⁺` and `D₁⁺ ⊗ D₂⁻`,
which the element `(1, diag(1, −1))` exchanges. Doubling the squared norm on the first summand
gives an equivalent norm in which `δ` is still continuous and irreducible, and its restriction
to `M⁰` is still an orthogonal sum of unitary nondegenerate limits. But `(1, diag(1, −1))` no
longer preserves the norm. The condition `δ.IsUnitary` in the second branch excludes this
realization.

## Sources

- L. Clozel and P. Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
  réductifs. II*, Ann. Sci. École Norm. Sup. (4) 23 (1990), 193–228 (source
  `clozel-delorme-1990-invariant-paley-wiener-II`): printed p. 194 (cuspidal parabolic
  subgroups, the set `M^` and the basic representations).
- A. W. Knapp and G. J. Zuckerman, *Classification of irreducible tempered representations of
  semisimple groups*, Part II, Ann. of Math. (2) 116 (1982), 457–501 (source
  `knapp-zuckerman-1982-tempered-classification-part-ii`): §12, printed p. 473 (nondegenerate
  data).
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Theorem 12.26, printed p. 460 (the nondegeneracy condition
  of the second branch); §II.5, items (1) and (4), printed pp. 35–36 (the discrete series
  `D_n^±`, `n ≥ 2`, and the limits `D₁^±` of `SL₂(ℝ)`).
