# Gram classes of the packet space of one cuspidal datum of `GL_n`

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumGramClassStatement` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It defines the proposition
`GeneralLinearCuspidalDatumGramClassStatement`, which states the spectral decomposition of
Mœglin–Waldspurger (§II.3, Théorème and Corollaire) for one cuspidal datum, written through Gram
matrices of countable families of vectors. The module does not prove it.

## Statement

Let `F` be a number field (with `AdeleQuotient F` compact) and `r, k : ℕ`. Let `d : Fin k → ℕ`
with `hd : ∑ j, (d j + 1) = r + 1`, and let `S j` be cuspidal realizations of `GL_{d j + 1}`
(`CuspidalOperatorRealization F (d j)`), each trivial on the positive split centre of its block
(`CuspidalPairPoles.IsTrivialOnSplitCentre`). Write `L²` for canonical `L²([GL_{r+1}])`
(`Lp ℂ 2 (canonicalMeasure F GL_{r+1})`); inner products are conjugate-linear in the first
argument, as in Mathlib. Then there are a type `Ω` of classes and families
`f ω : ℕ → L²` such that:

1. the packet space `cuspidalDatumPacketSpace F r d hd S`
   (`Langlands.Automorphic.GeneralLinearCuspidalDatumPacket`) lies in the closed span of all the
   vectors `f ω n`, over all classes `ω` and all `n`;

and for every class `ω`:

2. for every adelic point `g` and every `n`, the right translate
   `canonicalL2RightAction … g (f ω n)` lies in the closed span `D_ω` of the vectors `f ω n`,
   `n ∈ ℕ`;
3. for every finite place `p` and every `n` there is `n₀` such that `f ω n₀` is fixed by
   `GL_{r+1}(𝒪_p)` (`Correspondence.sphericalSubgroup`) under the local action
   `canonicalL2LocalAction F r p`, and `f ω n - f ω n₀` is orthogonal to every vector fixed by
   `GL_{r+1}(𝒪_p)`. So `f ω n₀` is the orthogonal projection of `f ω n` to the fixed vectors;
4. there are:
   - a grouping of the blocks into `l` intervals, as in
     `GeneralLinearCuspidalDatumIntervalComponentStatement`. It consists of lengths
     `m : Fin l → ℕ`, a bijection `e : (Σ i, Fin (m i)) ≃ Fin k` from positions to blocks, and
     labels `c : Fin l → Fin k`. Each label `c i` is `e (i, u)` for some `u`, every block
     `e (i, u)` has size `d (c i) + 1`, and `hsize : ∑ i, m i * (d (c i) + 1) = r + 1`;
   - actual spectral presentations `Q i` of the labels `S (c i)`
     (`CuspidalSpectralPresentation.{0, 0}`);
   - an additive Haar measure `dz` on `IntervalCentreSpace m (fun i => d (c i) + 1)`;
   - a field `K` of positive semidefinite kernels on `ℕ` (`PositiveKernel ℕ`) over that
     space, with measurable entries `z ↦ K z i j` and integrable diagonal entries
     `z ↦ K z n n`,

   such that `⟪f ω i, f ω j⟫ = ∫ K z i j dz` for all `i, j`, and the following holds at every
   finite place `p` outside the exceptional sets of all `Q i`. There are interval Satake
   parameters `a i : Fin (m i * (d (c i) + 1)) → ℂˣ` whose multisets are the Speh multisets
   `∑_{j < m i} |ϖ_p|^{(m i + 1)/2 − (j + 1)} · (eigenvalues of Q i at p)`. Moreover, if a
   smooth vector `x` fixed by `GL_{r+1}(𝒪_p)` equals `f ω n`, then for every
   `i : Fin (r + 2)` there is `n'` such that the standard spherical Hecke operator `T_i`
   (`smoothSphericalHeckeAction` of `standardHeckeElement … i`) sends `x` to `f ω n'`, and for
   almost every `z`, for all `j`,

   `K z n' j = conj (c_i(intervalEigenvalues m (fun i => d (c i) + 1) hsize a q_p z)) · K z n j`,

   where `c_i` is `standardHeckeScalar … i` and `q_p` is the residue cardinality at `p`.

## Relation to Mœglin–Waldspurger

C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. 22
(1989), 605–674 (`moeglin-waldspurger-1989-residual-spectrum`, SHA-256
`a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`). Printed page `x` is PDF
page `x − 603`.

- **The datum.** The hypotheses of §II.1 (pp. 643–645) hold for the data here: the page of
  `GeneralLinearCuspidalDatumIntervalComponentStatement` shows this for `ρ` unitary, `ξ`
  trivial on `A_G`, and hypothesis `(1)`. MW fix a conjugacy class `χ` of pairs (p. 643),
  written `𝔛` here; take the class of the pair `(M, ρ)` of the datum. It is finite, since its
  members permute the blocks. For a pair `(M, ρ)` of `𝔛`, `𝐈(ρ)` is the space of holomorphic,
  Paley–Wiener, `K`-finite functions on `X(M)` with values in `I(ρ)` (p. 644). MW say that this gives `𝐈(ρ)` an action of `G(𝔸)`.
  A right translation at an archimedean place need not preserve `K`-finiteness, so below the
  sections are only acted on by operators at finite places: the projections `e_{K_p}` to
  `GL_{r+1}(𝒪_p)`-invariants and the spherical Hecke operators. On a section fixed by an open
  compact subgroup these are finite averages of right translations by `G(F_p)`. They act on
  each `I(ρ, s)` and preserve holomorphy, the Paley–Wiener condition and `K`-finiteness.
  For `φ ∈ 𝐈(ρ)` and `φ′ ∈ 𝐈(ρ′)`, with `(M, ρ)` and `(M′, ρ′)` in `𝔛`, p. 645 defines
  `⟨φ′, φ⟩` and maps `A : 𝐈(ρ) → L²_𝔛` with `⟨φ′, φ⟩ = ⟨A′φ′, Aφ⟩`. Moreover `L²_𝔛` is the
  completion of the images of the maps `A`, as `(M, ρ)` runs through `𝔛` (p. 645). By its
  definition on p. 643, `L²_𝔛` is Langlands' closed subspace `L²_{𝔛̃}` of the functions whose
  cuspidal support lies in the equivalence class `𝔛̃` containing `𝔛` (introduction, p. 605).
  The packet space is the closure of the image of `A` for the ordered tuple `(d, S)`, so it
  lies in `L²_𝔛`.
- **Interval data and fibres.** §II.2, p. 645, defines the interval data `p`: lengths
  `p_1, …, p_r` and cuspidal spaces `W_1, …, W_r` with `(M_p, W_p) ∈ 𝔛`. They give `l`, `m`,
  `e` and `c` above (MW's `r` is `l` here). Since `(M_p, W_p)` is a permutation of the blocks
  of `(d, S)` and all blocks of an interval carry the same space, they have the same size.
  §II.3, p. 647, defines the representations `I(J_p, z)` and states that for almost every place
  `v`, `N(w_p, s)_v` is the identity on the `K_v`-invariant element. On `I(J_p, z(s))` the
  invariant sesquilinear form `«,»` of pp. 647–648 is hermitian when `Re(s) = λ(p)`. `Z(p)`
  carries the measure `d_p z` deduced from `d_p s` (p. 648). Its real parametrization by
  imaginary parts is `IntervalCentreSpace`.
- **The maps `A_p`.** p. 648 defines `A_p φ : Z(p) → I(J_p)` for Paley–Wiener sections `φ` and
  gives `⟨φ′, φ⟩^T_p = c_p ∫^T_{Z(p)} «A′_p φ′(z), A_p φ(z)» d_p z`. The superscript `T`
  denotes the region `‖Im(s)‖ ≤ 2T` defined at the end of §II.2 (p. 646), transported to
  `Z(p)` by `z(s)`. The Gram identity below uses only the untruncated Théorème (i) of p. 649,
  not this truncated pairing. Formulas (1)–(2) on p. 648 relate the members `τp` of the class
  `{p}` of `p`: `Φ_{τp}(τz) = M(τ, J_p, z) Φ_p(z)`, and `M(τ, J_p, z)` preserves `«,»`. So on
  the class space `L_{p}` (p. 649) the norm `∑_{p′ ∈ {p}} c_{p′} ∫ «Φ_{p′}(z), Φ_{p′}(z)» dz`
  is `∫_{Z(p)} «Φ_p(z), Φ_p(z)» dz_p` for a single measure `dz_p`. That measure is a sum of
  images of Haar measures under the affine bijections `τ`, hence a multiple of a Haar measure
  on `Z(p)`. The multiple is positive when `L_{p} ≠ 0`, because the class norm is a norm and
  `«,»` is positive definite (p. 649).
- **Théorème and Corollaire** (p. 649). (i) `⟨φ′, φ⟩ = ∑_{{p} ∈ p°} «A_{p}φ′, A_{p}φ»` for
  `φ ∈ 𝐈(ρ)`, `φ′ ∈ 𝐈(ρ′)` and any two pairs `(M, ρ)`, `(M′, ρ′)` of `𝔛`;
  (ii) `⊕ L_{p}` is the completion of the images of the `A_{p}`, as `(M, ρ)` runs through
  `𝔛`; Corollaire: `L²_𝔛 = ⊕_{{p} ∈ p°} L_{p}`. On p. 649 MW also note that a collection
  of planes `{σV(p)}`, `p` fixed, carries an orthogonal projection defined on `L²_𝔛` which is
  `c_p A_{p}`. By (i) and (ii) the identification sends `Aφ` to the collection of the
  `A_{p}φ`.
- **Invariance of the class spaces.** On p. 649 MW obtain the spectral decomposition of `L²_𝔛`
  from the fields of Hilbert spaces obtained as completions of the images of the `A_{p}`. The
  uniqueness of spectral decompositions and Langlands' general results give (ii); MW cite these
  results in the form of the Main Theorem of J. Arthur, *Eisenstein series and the trace
  formula*, Proc. Sympos. Pure Math. 33, part 1 (1979), 253–274
  (`arthur-1979-eisenstein-series-trace-formula`, SHA-256
  `3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5` of the volume; Main
  Theorem (b), p. 256 = PDF p. 249). Part (b) of that theorem gives, for each associated class
  of parabolic subgroups, a unitary map from the space of collections of fields over the
  imaginary axis onto a closed `G(𝔸)`-invariant subspace of `L²`. As Arthur says after the
  theorem, it decomposes the regular representation of `G(𝔸)` into direct integrals of the
  induced representations `I_P(Λ)`. `G(𝔸)` acts on the fields of `L_{p}` pointwise, through
  the representations `Ī(J_p, z)`. These are unitary, since the form `«,»` is
  `G(𝔸)`-invariant (pp. 647–648). So the Corollaire decomposes `L²_𝔛` orthogonally into
  closed `G(𝔸)`-invariant subspaces `L_{p}`, and the orthogonal projection to each `L_{p}`
  commutes with every right translation by `G(𝔸)`.

**From MW to the families.** `Ω` is the set `p°` of classes with `L_{p} ≠ 0`. This set is
finite, but the statement allows any type. Fix a representative `p` of a class `ω`. Write
`P_ω` for the orthogonal projection of `L²` to the summand `L_ω` of `L²_𝔛`. Since `L_ω` is a
closed `G(𝔸)`-invariant subspace, `P_ω` commutes with every right translation by `G(𝔸)`.
Hence it commutes with `e_{K_p}` and the Hecke operators on `L²`, which are integrals of right
translations over `GL_{r+1}(𝒪_p)` and its double cosets.

*The countable family.* `L²_𝔛` is the closed span of the union of the images `A(𝐈(ρ′))` over
the finitely many pairs `(M′, ρ′)` of `𝔛`. This union lies in the separable space `L²`, so it
has a countable subset whose span is dense in `L²_𝔛`. Choose a section mapping to each of its
elements. Close the resulting countable set of sections under the projections `e_{K_p}` and
the standard spherical Hecke operators at all finite places. These operators preserve each
`𝐈(ρ′)`, and a countable set closed under countably many maps stays countable. Enumerate the
result as `(φ_n)`, with `φ_n ∈ 𝐈(ρ_n)` for pairs `(M_n, ρ_n)` of `𝔛`, and write `Aφ_n` for
the image under the map `A` of the pair of `φ_n`. Put `f ω n = P_ω Aφ_n`. The maps `A` and
`A_p` commute with `e_{K_p}` and the Hecke operators, because these are finite averages of right
translations by `G(F_p)` on the sections. Then:

- (1) The packet space lies in `L²_𝔛`, the closed span of the `Aφ_n`. By the Corollaire,
  `Aφ_n = ∑_ω P_ω Aφ_n`, a finite sum of vectors `f ω n`.
- (2) `P_ω` is continuous and maps `L²_𝔛` onto `L_ω`. The span of the `Aφ_n` is dense in
  `L²_𝔛`, so the closed span `D_ω` of the `f ω n`, `n ∈ ℕ`, is `L_ω`. `L_ω` is invariant under
  `G(𝔸)`, so every right translate of `f ω n` lies in `D_ω`. This translates vectors of the
  completed space `L_ω` only, never the sections `φ_n`.
- (3) holds with `φ_{n₀} = e_{K_p} φ_n`. Indeed `f ω n₀ = P_ω e_{K_p} Aφ_n = e_{K_p} f ω n`,
  and `e_{K_p}` is the orthogonal projection of `L²` to the `GL_{r+1}(𝒪_p)`-fixed vectors.
- The Gram identity in (4) holds with `K z i j = w_p «A_p φ_i(z), A_p φ_j(z)»`, where
  `dz_p = w_p dz` for a Haar measure `dz` and `w_p > 0`. Here `A_p φ_i` is formed with the
  pair of `φ_i`, and its values lie in the spaces `I(J_p, z)`, which depend only on `p`.
  This uses Théorème (i), whose two sections may come from different pairs of `𝔛`, the
  Corollaire, and (1)–(2) on p. 648, with the hermitian form taken conjugate-linear in its first
  argument. Positivity of `«,»` makes every `K z` positive semidefinite. The fields are
  measurable, and the class norm is finite, so the diagonal is integrable.
- **Hecke clause.** At a place where all data are unramified, let `x = f ω n` be fixed by
  `GL_{r+1}(𝒪_p)`. By (3), `x = e_{K_p} x = f ω n₀` with `φ_{n₀} = e_{K_p}φ_n`. The
  identification of the Corollaire is injective and `«,»` is positive definite. So `A_p φ_n`
  and `A_p e_{K_p}φ_n` agree almost everywhere, and the rows `n` and `n₀` of `K` agree almost
  everywhere. `T_i` commutes with `P_ω`, `A` and `A_p`, so `T_i x = f ω n'` with
  `φ_{n'} = T_i e_{K_p}φ_n`. The vector `A_p e_{K_p}φ_n(z)` is `K_p`-fixed in `I(J_p, z)`,
  where `T_i` acts by `c_i` of the Satake parameters. These are the Speh parameters of the
  intervals translated by `z`, as in `GeneralLinearCuspidalDatumIntervalComponentStatement`.
  The conjugate appears because the first argument of `«,»` is conjugate-linear.

The statement records these consequences of §II.3 only. The module
`Langlands.Automorphic.GeneralLinearCuspidalDatumIntervalComponentFromGram` derives
`GeneralLinearCuspidalDatumIntervalComponentStatement` from it.
