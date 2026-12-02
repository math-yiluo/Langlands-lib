# Zeta data of a representation induced from a maximal parabolic subgroup

Module `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataStatement`,
namespace `Langlands.GodementJacquet.SimpleAlgebra`. It states one proposition,
`IdempotentInductionZetaDataStatement`, and contains no proof.

In words: let `B` be a central simple algebra over a finite extension `F` of `ℚ_p`, `e ≠ 0, 1`
an idempotent of `B`, and `σ'`, `σ''` admissible representations of the unit groups of the
corners `e B e` and `(1 − e) B (1 − e)` on which `Fˣ` acts by scalars. If `σ'` and `σ''` have
zeta data, then so has the normalized induced representation `Ind(Bˣ, P_e, σ' ⊗ σ'')`. The
model is Theorem 3.4 of Godement–Jacquet (1972); the zeta data are consequences of the
assertions (1), (2) and (4) of their Theorem 3.3 (convergence, rationality, functional
equation).

## Library notation

* `F : PadicField p` is a finite extension of `ℚ_p` (module `Langlands.LocalField.Definitions`)
  and `TF : F.TopologicalData` gives it its local-field topology (`TF.topology`); `TF.valuativeRel`
  and `TF.localField` make `F` a nonarchimedean local field (`IsNonarchimedeanLocalField`),
  which the definition of the induced representation uses. `TF.residueCardinality` is the
  cardinality `q` of the residue field and `TF.normalizedAbs` the normalized absolute value
  `|·|` (module `Langlands.LocalField.Normalization.Definitions`).
* `UnitaryAdditiveCharacter F.Carrier` (module `Langlands.HarmonicAnalysis.Basic`) is a
  continuous additive character of `F` with values in the unit circle, different from the
  trivial character.
* `Langlands.IsAdmissible σ` (module `Langlands.Representation.Smooth.Definitions`) says that
  every vector is fixed by an open subgroup and that the fixed vectors of each open subgroup form
  a finite-dimensional space.
* `B` and its corners `he.Corner = e B e` and `he.one_sub.Corner = (1 − e) B (1 − e)` (Mathlib's
  `IsIdempotentElem.Corner`) carry their module topologies over `F` and their Borel σ-algebras;
  the unit groups carry Mathlib's topology of units.
* `idempotentInduced F he σ' σ''` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction`) is the normalized
  induced representation `Ind(Bˣ, P_e, σ' ⊗ σ'')`: right translation on the functions
  `f : Bˣ → V' ⊗ V''` fixed under right translation by an open subgroup and satisfying
  `f(p g) = δ_P(p)^{1/2} (σ'(e p e) ⊗ σ''((1 − e) p (1 − e))) f(g)` for `p` in the parabolic
  subgroup `P_e = {g ∈ Bˣ : (1 − e) g e = 0}` (`B` is finite-dimensional), where `δ_P(p)` is the
  modulus of conjugation by `p` on its unipotent radical `U_e = 1 + e B (1 − e)`. For smooth `σ'`
  and `σ''` this is `Ind(G, P, σ' ⊗ σ'')` of Godement–Jacquet, (2.8.1)–(2.8.2).
* `HasSimpleZetaData q absF n ψ π` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData`): there are a nonzero
  `gam : RatFunc ℂ` and an additive Haar measure `meas` such that for every Schwartz–Bruhat
  function `Φ` and every coefficient `f` of `π` extended by zero, `Z(Φ, s + (n − 1)/2, f)` and
  `Z(Φ̂, s + (n − 1)/2, f̌)` converge absolutely on a right half-plane, which may depend on `Φ`
  and `f`, and agree there with rational functions `R(q^(-s))` and `R'(q^(-s))`, and
  `R'(q^(-(1 − s))) = gam(q^(-s)) R(q^(-s))` wherever defined. Here `Φ̂` is the Fourier
  transform for `ψ`, the reduced trace (`F` has characteristic `0`) and `meas`, and
  `f̌(x) = f(x⁻¹)`.

## The statement

`IdempotentInductionZetaDataStatement` is the following proposition. Let `p` be a prime,
`F : PadicField p` with `TF : F.TopologicalData`, and `n : ℕ`. Let `B : Type` be a
finite-dimensional `F`-algebra with `Algebra.IsCentral F B`, `IsSimpleRing B` and
`Module.finrank F B = n ^ 2`. Let `e : B` with `he : IsIdempotentElem e`, `e ≠ 0`, `e ≠ 1`, and
let `n' n'' : ℕ` with `Module.finrank F (e B e) = n' ^ 2` and
`Module.finrank F ((1 − e) B (1 − e)) = n'' ^ 2`. Let `ψ` be a unitary additive character of `F`
different from `1`. Let `σ' : Representation ℂ (e B e)ˣ V'` and
`σ'' : Representation ℂ ((1 − e) B (1 − e))ˣ V''` be admissible, such that for every `a ∈ Fˣ`
there are complex numbers `c'`, `c''` with `σ'(a · e) = c' · 1` and `σ''(a · (1 − e)) = c'' · 1`
(the scalar `a` of each corner is the image of `a` under `algebraMap`). If

`HasSimpleZetaData q |·| n' ψ σ'` and `HasSimpleZetaData q |·| n'' ψ σ''`,

then `HasSimpleZetaData q |·| n ψ (idempotentInduced F he σ' σ'')`, with `q = TF.residueCardinality`
and `|·| = TF.normalizedAbs`.

`σ'` and `σ''` need not be irreducible, and the induced representation need not be irreducible.

## Relation with Theorem 3.4 of Godement–Jacquet

By Wedderburn's theorem `B ≅ M_m(D)` with `D` a central division algebra of dimension `d²` and
`n = m d`. An idempotent `e ≠ 0, 1` is conjugate to `diag(1_{m'}, 0_{m''})` with
`m = m' + m''`, `m', m'' ≥ 1`; then `e B e ≅ M_{m'}(D)`, `(1 − e) B (1 − e) ≅ M_{m''}(D)`, so
`n' = m' d` and `n'' = m'' d`, `P_e` is a maximal proper parabolic subgroup of `GL_m(D)` and
`P_e / U_e ≅ GL_{m'}(D) × GL_{m''}(D)`.

Theorem 3.4 (printed p. 36) considers admissible representations `σ'` of `GL_{m'}(D)` and `σ''`
of `GL_{m''}(D)`, not assumed irreducible, with quasi-characters `ω'`, `ω''` of `Fˣ` such that
`σ'(a) = ω'(a) 1` and `σ''(a) = ω''(a) 1`, and `π = Ind(G, P, σ' ⊗ σ'')`. It asserts: if the
assertions of Theorem 3.3 hold for `σ'`, `σ''` and their contragredients, then they hold for `π`
and `π̌`. The scalar hypothesis of the proposition is the existence of `ω'` and `ω''`.

The proof of Theorem 3.4 (printed pp. 37–42) treats the assertions one at a time.

* For `Φ` on `M_m(D)` the function `Φ^∼(x, y) = ∫ Φ((x u; 0 y)) du` lies in the
  Schwartz–Bruhat space of `M_{m'}(D) × M_{m''}(D)`, and its Fourier transform is obtained from
  `Φ̂` in the same way (Lemma 3.4.0, printed p. 38).
* For a coefficient `f` of `π` the Iwasawa decomposition `G = P K` and integration over `U`
  write `Z(Φ, s + (n − 1)/2, f)` as a finite sum
  `Σ c_{ij} Z(Φ'_j, s + (n' − 1)/2, f'_i) Z(Φ''_j, s + (n'' − 1)/2, f''_i)` with coefficients
  `f'_i` of `σ'`, `f''_i` of `σ''` and Schwartz–Bruhat functions `Φ'_j`, `Φ''_j` (formulas
  (3.4.1)–(3.4.5), printed pp. 39–41). This gives assertion (1) for `π` from assertion (1) for
  `σ'` and `σ''`, and rationality (assertion (2)) from that of the factors (printed p. 41).
* The same computation for `Φ̂` and `f̌` writes `Z(Φ̂, s + (n − 1)/2, f̌)` as the corresponding
  sum of products of zeta integrals of `Φ̂'_j`, `Φ̂''_j` and the coefficients `f̌'_i`, `f̌''_i` of
  the contragredients, with the same constants `c_{ij}`. The functional equations of `σ'` and
  `σ''` then give the functional equation of `π` with the product of the two gamma factors
  (assertion (4), printed p. 42). The signs `(−1)^{m'(d−1)}` and `(−1)^{m''(d−1)}` of
  Theorem 3.3 (4) for `σ'` and `σ''` multiply to the sign `(−1)^{m(d−1)}` for `π`, since
  `m = m' + m''`.

Assertion (3) for `π` is proved afterwards (printed pp. 42–45) and uses assertion (3) for `σ'`
and `σ''`; it is not part of `HasSimpleZetaData`. The steps above use only assertions (1), (2)
and (4) for `σ'` and `σ''` and the convergence and rationality of the zeta integrals of the
coefficients `f̌'_i`, `f̌''_i`, which are the data recorded by `HasSimpleZetaData σ'` and
`HasSimpleZetaData σ''`. Since each sum is finite, a half-plane of convergence for each product
of factors gives one for the sum, so the half-planes need not be uniform in `Φ` and `f`.
Theorem 3.4 itself assumes the full assertions of Theorem 3.3 for `σ'`, `σ''` and their
contragredients; the proposition is the transfer of the weaker data of `HasSimpleZetaData`
that this argument supports, and needs its own proof. The functional equation of `π̌` is not needed
separately: it follows from that of `π` by Fourier inversion, since `Φ̂̂(x) = Φ(−x)` for the
self-dual measure and `f(−x) = ω(−1) f(x)`.

The Haar measures are existential in `HasSimpleZetaData`; Godement–Jacquet use the self-dual
measures on `M_m(D)`, `M_{m'}(D)` and `M_{m''}(D)`, related by `dm = dx dy du dv`
(printed p. 38). The gamma factor of `π` is then the product of those of `σ'` and `σ''`.

## Sources

* R. Godement, H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
  260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
  `86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
  page − 10). The induced representation, (2.8.1)–(2.8.2), printed pp. 11–12. Theorem 3.3,
  printed pp. 30–31. Theorem 3.4 and its hypotheses, printed p. 36. Its proof: Lemma 3.4.0,
  printed pp. 37–38; (3.4.1)–(3.4.5) and assertions (1), (2), printed pp. 39–41; assertion (4),
  printed p. 42; assertion (3), printed pp. 42–45.
