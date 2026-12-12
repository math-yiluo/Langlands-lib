# Essentially square-integrable representations as segment heads

`Langlands.AllFieldBZ.SegmentHeadSquareIntegrableStatement` collects five facts about the
representations `L(Δ)` of `GL_r(F)` attached to segments, for a nonarchimedean local field
`F : Type` with its own topology and valuation. Their main source is Zelevinsky, *Induced
representations of reductive p-adic groups II*, §9: Theorem 9.3, due to Bernstein, says that
the irreducible quasi-square-integrable representations of `GL_r(F)` are exactly the `⟨Δ⟩^t`,
which are the `L(Δ)` here.

This file states the facts and does not prove them.

## The data

- `T = LocalFieldData.ofInstances F` is `F` with its own topology, valuation and local-field
  structure, the topological data of the packaged field `LocalFieldPackage.ofField F`.
- A segment `Δ : Segment T` has a base `Δ.base` (a cuspidal datum: a rank `R = Δ.rank` and a
  supercuspidal class of `GL_R(F)`), a positive length `m = Δ.length` and degree
  `Δ.degree = m R`.
- `IsSegmentHead T Δ π` (module
  `Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProducts`) says that `π` is an
  irreducible quotient of the normalized induction `A × Aν × ⋯ × Aν^(m-1)` for a representative
  `A` of the base, with `ν = |det|`, and that all irreducible quotient maps have the same kernel.
  This is Zelevinsky's `⟨Δ⟩^t`, the unique irreducible quotient of `ρ × νρ × ⋯ × ρ'` (§9.1).
- "Essentially square-integrable" is `JacquetLanglands.IsEssentiallySquareIntegrable`: some
  twist by `|det|^(-s)`, `s` real, is admissible, has a unitary central character and has
  square-integrable matrix coefficients modulo the centre. Zelevinsky calls this
  quasi-square-integrable.

## The assertion

1. Every irreducible essentially square-integrable representation `π` of `GL_r(F)`, `r > 0`, on a
   complex vector space `W : Type` is equivalent to the transport, along
   `GeneralLinear.reindex (finCongr h)` for some `h : r = Δ.degree`, of some `π'` with
   `IsSegmentHead T Δ π'`.
2. Every `π` with `IsSegmentHead T Δ π` is essentially square-integrable.
3. Let `A` represent `Δ.base` with central character `ωρ`. Every `π` with
   `IsSegmentHead T Δ π` has a central character `ω`, and `ω(ζ) = ωρ(ζ)^m` for every root of
   unity `ζ` in `F^×`, that is, for every `ζ` in `rootsOfUnity k F` with `k > 0`. (Mathlib's
   `rootsOfUnity 0 F` is all of `F^×`, which the hypothesis `k > 0` excludes.)
4. Any two `π`, `π'` with `IsSegmentHead T Δ π` and `IsSegmentHead T Δ π'` are equivalent.
5. Every segment `Δ` has some `π` with `IsSegmentHead T Δ π`.

## Mathematical origin

- Parts 1 and 2 are the two directions of Theorem 9.3. Zelevinsky derives that `⟨Δ⟩^t` is
  quasi-square-integrable from Casselman's criterion and the Jacquet module formula 9.1 (*);
  the converse is Bernstein's and its proof is omitted in Zelevinsky's paper.
- Part 3: the centre acts on `A × Aν × ⋯ × Aν^(m-1)` through the product of the central
  characters of the factors, `ωρ · (ωρ |·|^R) ⋯ (ωρ |·|^((m-1)R))`, so every irreducible quotient
  has this central character. The factors `|·|^(iR)` are trivial on roots of unity.
- Parts 4 and 5: `A × Aν × ⋯ × Aν^(m-1)` has a unique irreducible quotient (Zelevinsky, §9.1,
  with §2.10), and it does not depend on the representative `A`.

## Sources and provenance

- A. V. Zelevinsky, *Induced representations of reductive p-adic groups II. On irreducible
  representations of GL(n)*, Ann. Sci. ENS (4) 13 (1980), 165–210. Source
  `zelevinsky-1980-induced-ii`. §9.1, printed p. 197: `⟨Δ⟩^t` as the unique irreducible quotient
  of `ρ × νρ × ⋯ × ρ'`. §9.3, printed p. 198: Theorem (I. N. Bernstein) on
  quasi-square-integrable representations.
