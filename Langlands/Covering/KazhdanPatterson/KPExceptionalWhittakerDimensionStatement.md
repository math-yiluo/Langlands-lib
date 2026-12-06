# The dimension of the Whittaker functionals on an exceptional representation

`KPExceptionalWhittakerDimensionStatement` states Theorem I.3.5 of Kazhdan and Patterson
(p. 79). Let `F` be a nonarchimedean local field containing a primitive `n`-th root of unity,
with residue characteristic not dividing `n`. Consider the parameter-`c` cover of `GL_m(F)` for
a matrix size `m ≥ 1`. Then the space of Whittaker functionals on every exceptional
representation `V₀(ω')` has dimension `N`, an explicit count of orbits of the symmetric group
`S_m`.

The letter `r` has two meanings on this page. Kazhdan and Patterson write `r` for the matrix
size. In the section on the orbit count, `r` is this matrix size. It is also the argument of the
orbit-count declarations there, as in `kpWhittakerRho r` and `kpFreeDotOrbitImageCount r n c`.
The Lean statement writes the matrix size as `r + 1` for a Lean index `r : ℕ`, so that every
positive size occurs. In the section on the statement, `r` is this Lean index, the cover is a
cover of `GL_{r+1}(F)`, and the count is `kpFreeDotOrbitImageCount (r + 1) n c`.

## The orbit count

Kazhdan and Patterson define `N` on pp. 77–79. The Lean definitions follow them.

- **`kpWhittakerRho r`** is the vector `ρ = (1, 2, …, r)` of p. 78, indexed by `Fin r`.
- **`kpDotAction w m`** is the dot action `w[m] = w(m − ρ) + ρ` of p. 78 of the permutation `w`
  on `m ∈ ℤ^r`. Here `w(m)_i = m_{w⁻¹(i)}`, so `w(m) = (m_{w⁻¹(1)}, …, m_{w⁻¹(r)})`. The other
  convention, `w(m)_i = m_{w(i)}`, replaces `w[m]` by `w⁻¹[m]`. This gives the same orbits, so
  `N` does not depend on the convention. The dot action preserves `∑_i m_i`, and it induces an
  action on `ℤ^r/nℤ^r`.
- **`IsKPFreeDotOrbit n m`** says that only the identity fixes `m` modulo `n`, that is
  `w[m] ≡ m (mod n)` implies `w = 1`. Equivalently, the orbit of the class of `m` in `ℤ^r/nℤ^r`
  is free: it has `r!` elements.
- **`IsKPWhittakerLatticeVector n c f`** is membership of `f` in the lattice
  `Λ = {f ∈ ℤ^r : f_j ≡ (2c + 1) ∑_k f_k (mod n) for all j}` of p. 77. Here is where `Λ` comes
  from. For a uniformizer `π` and `f ∈ ℤ^r`, let `π^f` be the canonical lift of
  `diag(π^{f_1}, …, π^{f_r})`. On the torus the cocycle is
  `σ(x, y) = ∏_{i<j} (x_i, y_j) · (det x, det y)^c`, so the commutator of `x` with `y`
  is `∏_{i,j} (x_i, y_j)^{2c+1} · ∏_i (x_i, y_i)^{-1}`. Hence `π^f` commutes with the lifts of
  the torus elements `diag(1, …, b, …, 1)` exactly when `f_j ≡ (2c + 1) ∑_k f_k (mod n)` for
  all `j`. Kazhdan and Patterson use the standard maximal isotropic subgroup `H_*` (end of §I.1,
  which needs `|n| = 1`). Its image is
  `{diag(λ_i) : ord(λ_i) ≡ (2c + 1) ∑_j ord(λ_j) (mod n)}`, and `{π^f : f ∈ A}` is a set of
  representatives for `H_* \ H` when `A` is a set of representatives for `ℤ^r/Λ` (p. 77). The
  lattice `Λ` contains `nℤ^r` and is invariant under permutations, so the dot action descends to
  `ℤ^r/Λ`.
- **`KPDotOrbitImageRel n c x y`**, for vectors `x`, `y` with free orbits modulo `n`, says that
  `y − w[x] ∈ Λ` for some permutation `w`. In other words, the class of `y` in `ℤ^r/Λ` lies in the
  image of the orbit of `x`. The relation is reflexive (`w = 1`) and transitive. It is symmetric
  because `w⁻¹[w[x] + λ] = x + w⁻¹(λ)`. The image in `ℤ^r/Λ` of the orbit of `x` modulo `n` is the
  dot orbit of the class of `x` in `ℤ^r/Λ`. So two images are equal or disjoint, and they are
  equal exactly when the vectors are related.
- **`kpFreeDotOrbitImageCount r n c`** is `Nat.card` of the quotient by this relation. This is
  the number `N` of Theorem I.3.5: "the number of images of free orbits of `W` acting on
  `ℤ^r/nℤ^r` (orbits of size `r!`) in `ℤ^r/Λ`". For `n ≥ 1` it is finite, since the classes
  correspond to orbits in the finite set `ℤ^r/Λ`. The statement assumes `n ≠ 0`.

**Remarks on `N`.** These follow from the definitions; they explain the count and are not used
by the statement.

1. *`Λ` modulo `n`.* If `f ∈ Λ`, then `f ≡ (a, …, a) (mod n)` with `a = (2c + 1) ∑_k f_k`, and
   `∑_k f_k ≡ ra` gives `a(r − 1 + 2rc) ≡ 0 (mod n)`. Conversely every such constant vector lies
   in `Λ`. So `Λ/nℤ^r = {(a, …, a) : a(r − 1 + 2rc) ≡ 0 (mod n)}`. This is the computation
   at the end of the proof on p. 80. Adding a constant vector commutes with the dot action, so
   freeness modulo `n` depends only on the class modulo `Λ`.
2. *`N` counts free orbits in `ℤ^r/Λ`.* Suppose `x` is free modulo `n` and `w[x] ≡ x (mod Λ)`.
   Then `w[x] ≡ x + (a, …, a) (mod n)` with `a` as in remark 1. Put `y = x − ρ`. Then
   `y_{w⁻¹(i)} ≡ y_i + a`, so along every cycle of `w`, of length `L`, `La ≡ 0`. Let `d` be the
   order of `a` in `ℤ/nℤ`. Then `d` divides every cycle length, hence `d ∣ r`. Also
   `d ∣ r − 1 + 2rc`, so `d ∣ 1` and `a ≡ 0`. Freeness then gives `w = 1`. So the images of the
   free orbits modulo `n` are exactly the free dot orbits of `S_r` on `ℤ^r/Λ`, and `N` is their
   number.
3. *`GL_1`.* For `r = 1` every vector is free, `Λ = (n/gcd(n, 2c))ℤ`, and `N = n/gcd(n, 2c)`.
   This agrees with Lemma I.3.2 (`KPWhittakerDimensionStatement`). The exceptional
   representation is the whole principal series, the Whittaker functionals are all linear forms
   on it, and the maximal abelian subgroup of the covered torus has index `n/gcd(n, 2c)`. In
   particular `N = 1` for `r = 1` whenever `n ∣ 2c`.

## The statement

`KPExceptionalWhittakerDimensionAtCover σ H c hn hA hσ` is the assertion at one cover. Here `σ`
is a central cocycle on `GL_{r+1}(F)` with values in `μ_n(F)` whose restriction to the diagonal
torus is the Kazhdan–Patterson pairing `torusPairing H c` (premise `hσ`). The assertion
quantifies over the following data:

- a local splitting datum `D`, which gives the cover its topology;
- a faithful coefficient character `ε`;
- an inducing datum `P` (a continuous character of a maximal abelian subgroup of the covered
  torus with coefficient action `ε`) whose central character is exceptional
  (`IsKPExceptionalCharacter`);
- a lift `g` of the permutation matrix of the longest element `Fin.revPerm`;
- a Haar measure `μ` on the lifted inversion subgroup;
- an intertwiner `I` from the principal series of `P` to that of its Weyl twist, given by the
  convergent long intertwining integral (`HasKPIntertwiningIntegral`);
- a nontrivial unitary additive character `ψ`.

The conclusion is
`Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) =
kpFreeDotOrbitImageCount (r + 1) n c`. Here `kpPrincipalSeriesIntertwinerImage hn I` is the
image of `I` as a genuine smooth representation, and `.obj.representation` is its underlying
representation of the cover on a complex vector space, which is what `kpWhittakerFunctionals`
takes. The natural number on the right is coerced to a cardinal. The image of `I` realizes
`V₀(ω')`, as on the page of `KPExceptionalImageStatement`. The functionals are the linear forms `ℓ` with
`ℓ(ρ(x) v) = θ(x) ℓ(v)` on the lifted unipotent radical, where `θ` is the standard character of
`ψ`, as in `KPWhittakerDimensionStatement`. Since the rank is a cardinal, the equation also
says that the space is finite dimensional.

`KPExceptionalWhittakerDimensionStatement` asserts this for the covers of Kazhdan and Patterson.
Its binders are those of `KPExceptionalImageStatement` with rank `r + 1`:

- `n ≠ 0` in `F`, and a primitive `n`-th root of unity in `F`;
- the arithmetic Hilbert symbol `KTheory.hilbertNormResiduePairing` or its inverse as `H`;
- the centrality of the Steinberg kernel, and a homomorphism `ψ` from it to `μ_n(F)` with root
  defects `H(x, y)^{-1}`;
- the cocycle `steinbergKPCocycle` with parameter `c`, and any proof `hσ` of its diagonal
  formula.

The statement adds the hypothesis `LocalField.residueNormalizedAbsoluteValue F (n : F) = 1`,
which is `|n|_F = 1`, the hypothesis of Theorem I.3.5.

## Relation to Kazhdan and Patterson

- **Which representation.** Kazhdan and Patterson compute with the standard maximal isotropic
  subgroup `H_*` and a particular extension `ω'` of `ω` (p. 77). The statement quantifies over
  every maximal abelian subgroup, every extension and every intertwiner given by the integral.
  The dimension does not depend on these choices. The class of the principal series depends
  only on `ω` (p. 58), and so does the class of `V₀(ω')` (remark after Theorem I.2.9, p. 73).
  Changing the Haar measure or the lift `g` multiplies the integral by a nonzero scalar and does
  not change the image.
- **Which additive character.** Kazhdan and Patterson fix `ψ` of conductor `R_F` for their Gauss
  sums (p. 77). The statement takes every nontrivial `ψ`. The dimension does not depend on `ψ`.
  Every nontrivial character of `F` is `x ↦ ψ(ax)` for some `a ∈ Fˣ`. Conjugation by the lift
  of a diagonal element `t` turns the standard character of `ψ` into the character
  `x ↦ ψ(∑_i t_i t_{i+1}^{-1} x_{i,i+1})`, and some `t` makes all coefficients equal to `a`.
  The lift `t̃` of `t` lies in the lifted Borel subgroup, which normalizes its unipotent radical,
  the group on which the functionals are tested. So `ℓ ↦ ℓ ∘ ρ(t̃)` carries the Whittaker
  functionals for one character bijectively onto those for the other.
- **The dimension.** `Wh(V₀(ω'))` is the space of Whittaker functionals of p. 74, and `dim` is
  its complex dimension. Their condition on a linear form `λ` is `π'(n)λ = \overline{e(n)} λ`,
  where the dual action is `⟨π'(g)λ, v⟩ = ⟨λ, π(g)^{-1} v⟩`. Since `e` is unitary, this says
  `λ(π(n)v) = e(n) λ(v)` for all `n` and `v`. This is the Lean condition for the same additive
  character. The `e`-localization `V/⟨π(n)v − e(n)v⟩` on the same page, which is dual to
  `Wh(V)`, has the same sign. The source takes `e` of conductor `R_F`; the statement takes every
  nontrivial `ψ`, and the dimension does not depend on this choice, as explained above.
- **The count.** The definition of `N` reads as described above. Theorem I.3.5 does not describe
  `N` further; remarks 1–3 above are derived from its definition.

### The proof in the source

On pp. 74–77, the Whittaker functionals on the principal series are the combinations
`λ(c) = ∑_η c(η) λ_η` of the functionals `λ_η` of p. 74. Here `c` is a function on the covered
torus that transforms on the left under `H_*` by a character determined by `ω'`. Such a `c` is
determined by its values at the representatives `π^f`, `f ∈ ℤ^r/Λ`; this is the count of Lemma
I.3.2. Corollary I.3.4
(p. 78), derived from Lemma I.3.3, characterizes the `c` whose functional factors through
`V₀(ω')`. For each simple reflection `s`, `c(π^{s[f]})` must be an explicit multiple of `c(π^f)`.
On pp. 79–80 this forces `c(π^f) = 0` when `f` lies in a non-free orbit modulo `n`, by comparing
absolute values at the exceptional point. On each image of a free orbit, one value of `c`
determines the others consistently. This gives `N` independent solutions. Theorem I.3.5 is
the resulting count.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §I.1, printed p. 58 (PDF p. 25): the class of the principal series depends only on `ω`.
- §I.2, printed p. 73 (PDF p. 40): the remark after Theorem I.2.9, that the class of `V₀(ω')`
  depends only on `ω`.
- §I.3, printed pp. 74–77 (PDF pp. 41–44): Whittaker functionals, the functions `c`, the group
  `H_*`, the lattice `Λ` and the representatives `π^f`.
- §I.3, printed p. 78 (PDF p. 45): Lemma I.3.3, the vector `ρ`, the dot action `w[m]` and
  Corollary I.3.4.
- §I.3, printed pp. 79–80 (PDF pp. 46–47): Theorem I.3.5, Corollary I.3.6 and the proof of the
  theorem.
