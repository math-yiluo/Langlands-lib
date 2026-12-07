# The value at zero from regular orbital integrals on products of inner forms

`ProductInnerFormEllipticGermIdentityStatement` is the version for finite products of
`InnerFormEllipticGermIdentityStatement` (module
`Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement`). It
is the form needed after semisimple descent, where the centralizer of a semisimple
element of `GL_N` is a product `∏ᵢ GL_{dᵢ}(Kᵢ)` over finite extensions `Kᵢ` and its inner
form is a product of unit groups of central simple `Kᵢ`-algebras.

## Statement

The data are indexed by a finite type `ι`; all types lie in one universe.

- For each `i`, `K i` is a nonarchimedean local field of characteristic zero, and
  `A i`, `B i` are finite-dimensional central simple `K i`-algebras with their module
  topologies, Borel measurable structures on the algebras and on their unit groups.
  `A i ≃ₐ[K i] M_{n i}(K i)` and `B i ≃ₐ[K i] M_{m i}(D i)` for a division algebra `D i`,
  and the reduced degree of `B i` is `n i`.
- The products `∀ i, A i` and `∀ i, B i` carry the product topology, and their unit
  groups carry Borel measurable structures.
- `T i` is a field extension of `K i` of degree `n i` with its module topology, and
  `iA i : T i →ₐ[K i] A i`, `iB i : T i →ₐ[K i] B i`. The ring homomorphisms
  `jA : (∀ i, T i) →+* ∀ i, A i` and `jB` apply `iA i` and `iB i` in each coordinate.
- `ψ i` is a unitary additive character of `K i`, and the measures
  `reducedTraceUnitHaar (K i) (A i) (ψ i)` and `reducedTraceUnitHaar (K i) (B i) (ψ i)`
  are assumed σ-finite (needed to form product measures). `μA` and `μB` are measures on
  the unit groups of the products whose images under
  `MulEquiv.piUnits : (∀ i, A i)ˣ ≃* ∀ i, (A i)ˣ` are the product measures
  `Measure.pi` of these unit measures. `μT` is a Haar measure on `(∀ i, T i)ˣ`.
- `fA` and `fB` are Schwartz–Bruhat functions on `∀ i, A i` and `∀ i, B i`.

Hypothesis: for all `a : ∀ i, T i` in some neighborhood of `0` such that every `a i`
generates `T i` as a `K i`-algebra, the following holds. Put `CA` and `CB` for the
centralizers of `jA a` and `jB a` in the unit groups. For all right-invariant Haar measures
`μCA`, `μCB` on them whose images in the ambient unit groups are the images of `μT` under
`jA` and `jB`, all measures `νA`, `νB` on the quotients `CA \ (∀ i, A i)ˣ` and
`CB \ (∀ i, B i)ˣ` compatible with `μA, μCA` and `μB, μCB` (`IsCompatible`), and all
proofs of convergence of the orbital integrals, the orbital integrals agree:
`orbitalDistribution (jA a) νA _ fA = orbitalDistribution (jB a) νB _ fB`.

Conclusion: `fA 0 = (∏ i, (-1) ^ (n i - m i)) * fB 0`.

## Remarks

- The hypothesis asks for equality at all regular points of the common torus near zero,
  which is what a comparison of regular orbital integrals provides after descent. It
  avoids dilating test functions factor by factor.
- For one factor the statement follows from `InnerFormEllipticGermIdentityStatement`:
  for a generator `a` and `‖t‖ < 1`, the orbital integral at `a` of
  `scalarDilation (t⁻¹ ^ (2 * k)) f` is the orbital integral of `f` at `t ^ (2 * k) • a`,
  which has the same centralizer, and these points tend to zero.
- For several factors one route is induction on the factors: integrating over the
  orbits of fixed regular elements in all factors but one gives Schwartz–Bruhat functions
  on the remaining factor with matching orbital integrals, and the one-factor case
  evaluates them at zero. Alternatively, the germ expansion at zero of an orbital integral
  on the product has the products of nilpotent orbits as terms, and only the zero orbit
  has degree zero.

## Sources

The one-factor comparison follows Rogawski, *Representations of GL(n) and division
algebras over a p-adic field* (1983), Theorem 2.2 (printed p. 171) and §3 (printed
pp. 175–177); Clozel, *The fundamental lemma for stable base change* (1990), §7,
(7.4)–(7.5) (printed p. 299); and Arthur–Clozel, *Simple algebras, base change, and the
advanced theory of the trace formula* (1989), Chapter I, Lemma 3.7 (printed p. 27). The
product form and its normalizations are derived from these for the descended
centralizers, which are products.
