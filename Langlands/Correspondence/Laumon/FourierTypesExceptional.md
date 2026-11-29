# Exceptional irreducible middle extensions map to a sheaf of kernel type

This module states one geometric input of the classification of simple perverse Weil sheaves on
the affine line in `Langlands.Henniart.Laumon.WeilFourierTypeExchangeStatement` (module
`Langlands.Correspondence.Laumon.FourierTypes`). It states the result and does not prove it.

## Setting

As in `FourierTypes`: `k` is a finite field, `ℓ ≠ char k` a prime, `ψ : AddChar k (PadicAlgCl ℓ)`
a nontrivial additive character, and all sheaves are weil-conjectures' Weil sheaves
(`AlgebraicGeometry.WeilSheaf`) on `𝔸¹_k = affineLine k`.

- `D : WeilSheaf.LisseOnDenseOpen k ℓ` is a dense open immersion `j : U ↪ 𝔸¹` with a lisse Weil
  sheaf `F = D.sheaf` on `U`; `D.directImage` is the Weil sheaf `j_* F` on the line (the ordinary
  direct image, not shifted).
- `D.sheaf.IsIrreducibleLisse` (weil-conjectures' `WeilSheaf.IsIrreducibleLisse`): `F` is lisse,
  nonzero, and every lisse Weil subsheaf of `F` is zero or all of `F`.
- `D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j` (weil-conjectures'
  `WeilSheaf.HasLinearArtinSchreierConstituent`), for `a` in the algebraic closure of `k`: the
  restriction to `U ⊗ k̄` of the geometric Artin–Schreier sheaf `Lψ(a x)` is a quotient of a lisse
  subsheaf of the geometric sheaf `F|_{U ⊗ k̄}`, i.e. a geometric irreducible constituent of `F`.
  An irreducible lisse `F` with such a constituent is **exceptional**: it is excluded from type
  `(T3)` (`IsNonexceptional` is the negation of this condition for all `a`).
- `P : FourierPointDatum k ℓ` is a closed point datum of `FourierTypes` — a closed immersion
  `i : Z ↪ 𝔸¹`, the product `X' = Z × 𝔸¹` with its maps `q : X' → Z`, `i' = i × 1 : X' → 𝔸¹ × 𝔸¹`
  and finite `π : X' → 𝔸¹`, and a Weil sheaf `E` on `Z` — and `P.kernelSheaf ψ` is the Weil sheaf
  `π_*(i'^* Lψ(xx') ⊗ q^* E)` on the line. Its shift `P.kernelType ψ` by `[1]` is the object of
  type `(T2)` of Laumon (1.4.2) when `E` is simple.

## The statement

**`ExceptionalKernelMorphismStatement`.** For every finite field `k`, prime `ℓ ≠ char k`,
nontrivial `ψ`, every `D` with `D.sheaf` irreducible lisse, and every `a ∈ k̄` such that `Lψ(a x)`
is a geometric constituent of `D.sheaf`, there are a closed point datum `P` and a nonzero morphism
of Weil sheaves `f : j_* F ⟶ π_*(i'^* Lψ(xx') ⊗ q^* E)` on the line.

Nothing is required of the Weil sheaf `E` of the datum (in particular it need not be simple), and
the morphism need not be an isomorphism.

## Mathematical origin

The statement is derived from Laumon 1987, (1.4.2), pp. 148–149. There the simple perverse
sheaves on the line are sorted into types `(T1)`, `(T2)`, `(T3)`, and the middle extension `j_* F[1]`
of an irreducible lisse sheaf `F` which has a geometric subquotient `Lψ(x a')` is not of type
`(T3)`; such a middle extension is of type `(T2)`: with `s'` the closed point of parameter `a`
and `F'` a suitable irreducible sheaf on it,
`j_* F ≅ (pr_A)_*(Lψ(x·s') ⊗ pr_{s'}^* F')`. The note
`notes/henniart/laumon-local-fourier-weil-conjectures-design.md`, §4.2 (last paragraph), records
the argument: the restriction of `F` to the geometric fundamental group is semisimple, the orbit
of the geometric constituent `Lψ(a x)` under Frobenius is the closed point of parameter `a`, and
the induced sheaf from this closed point is the finite pushforward `π_*(i'^* Lψ(xx') ⊗ q^* E)`,
which is lisse on the whole line, so that `j_* F` is isomorphic to it.

An isomorphism `j_* F ≅ π_*(i'^* Lψ(xx') ⊗ q^* E)` with `F ≠ 0` is in particular a nonzero
morphism. The statement keeps only this weaker consequence: together with weil-conjectures'
classification `WeilComplex.simple_iff`, the Fourier transform of a closed point datum
(`WeilSheaf.nonempty_iso_fourierTransform_derivedLowerShriek_of_isPullback`) and the Fourier
equivalence of the perverse heart, it determines the type of `j_* F[1]` (a nonzero morphism from
the simple object `j_* F[1]` to the transform of the punctual object `i_* E` gives a nonzero
morphism from its inverse transform, which is simple, to `i_* E`; since a middle extension in
degree `−1` admits no nonzero morphism to an object in degree `0`, that inverse transform is
punctual, and `j_* F[1]` is of type `(T2)`).

## External declarations

The statement uses weil-conjectures' `WeilSheaf.LisseOnDenseOpen`,
`WeilSheaf.LisseOnDenseOpen.directImage`, `WeilSheaf.IsIrreducibleLisse` and
`WeilSheaf.HasLinearArtinSchreierConstituent` (namespace `AlgebraicGeometry`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), and `FourierPointDatum` and
`FourierPointDatum.kernelSheaf` of `FourierTypes`. `#print axioms` of
`ExceptionalKernelMorphismStatement` reports `propext`, `Classical.choice` and `Quot.sound`.
