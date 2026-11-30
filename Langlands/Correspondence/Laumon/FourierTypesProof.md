# Laumon's three perverse Weil types and their Fourier exchange: the proof

This module proves `Langlands.Henniart.Laumon.WeilFourierTypeExchangeStatement` (module
`Langlands.Correspondence.Laumon.FourierTypes`) as the theorem

- `Langlands.Henniart.Laumon.weilFourierTypeExchange : WeilFourierTypeExchangeStatement.{u}`.

For a finite field `k`, a prime `ℓ ≠ char k` and a nontrivial additive character
`ψ : AddChar k (PadicAlgCl ℓ)`, the statement asserts four things about Weil complexes on the
affine line `𝔸¹_k` (the three types and the closed point data are defined in
`Langlands.Correspondence.Laumon.FourierTypes`):

1. every simple object of the heart of perverse Weil complexes on the line
   (`WeilComplex.curvePerverse`) is of punctual type, of kernel type, or of nonexceptional type
   (`IsPunctualFourierType`, `IsKernelFourierType`, `IsNonexceptionalFourierType`);
2. for every closed point datum `P` (`FourierPointDatum`), the Fourier transform of the
   punctual complex `P.punctual = i_* E` is isomorphic to the kernel complex
   `P.kernelType ψ = π_*(i'^* Lψ(xx') ⊗ q^* E)[1]`;
3. for every closed point datum `P`, the Fourier transform of `P.kernelType ψ` is isomorphic
   to `[−1]^* i_* E (−1)`, the pullback of `P.punctual` along `x ↦ −x` with Laumon's Tate twist
   `(−1)` (`WeilComplex.tateTwist (-1)`);
4. the Fourier transform of a Weil complex of nonexceptional type is again of nonexceptional
   type.

`#print axioms weilFourierTypeExchange` reports `propext`, `Classical.choice` and
`Quot.sound`.

## Proof

The proof is the single application

```
weilFourierTypeExchange_of_exceptionalKernelMorphism exceptionalKernelMorphism
```

of two theorems of the Library:

- `weilFourierTypeExchange_of_exceptionalKernelMorphism` (module
  `Langlands.Correspondence.Laumon.FourierTypesReduction`) proves
  `WeilFourierTypeExchangeReduction`, the implication
  `ExceptionalKernelMorphismStatement → WeilFourierTypeExchangeStatement` in the same universe.
  It derives the closed-point formulas (2) and (3) from
  `Langlands.Correspondence.Laumon.FourierTypes.ClosedPoint`, and the classification (1) and the
  preservation (4) from the premise, the Fourier equivalence of perverse sheaves and the
  vanishing of morphisms from a middle extension in degree `−1` to a punctual complex in
  degree `0`; its Markdown page describes the argument.
- `exceptionalKernelMorphism` (module
  `Langlands.Correspondence.Laumon.FourierTypesExceptionalProof`) proves the premise
  `ExceptionalKernelMorphismStatement` (module
  `Langlands.Correspondence.Laumon.FourierTypesExceptional`): for an irreducible lisse Weil
  sheaf `F` on a dense open `j : U ↪ 𝔸¹_k` with a geometric constituent `Lψ(a x)`, `a ∈ k̄`,
  there are a closed point datum `P` and a nonzero Weil morphism from `j_* F` to the kernel
  sheaf `P.kernelSheaf ψ`.

Both theorems are stated and proved in universe `u`, which is the universe of the target
statement.

## Source

The classification into the three types and the two transform formulas are Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*
(Publ. Math. IHÉS 65, 1987), (1.4.2) and Théorème (1.4.2.1), pp. 148–149. The classification of
simple perverse sheaves into punctual complexes and middle extensions used in the reduction
is Beilinson–Bernstein–Deligne, *Faisceaux pervers* (Astérisque 100, 1982), (4.3.1)(ii),
p. 112.
