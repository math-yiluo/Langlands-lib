# Independence of the geometric fibre for the λ-adic Frobenius operators

`geometricFibreIndependence` proves `LambdaAdicWeilSheaf.GeometricFibreIndependenceStatement`.
Deligne (*La conjecture de Weil II*, §1.1.14) treats a Weil sheaf on a scheme `X₀` over a finite
field `k` as a sheaf on the geometric fibre `X̄`. The theorem shows that the λ-adic Frobenius
operators do not depend on the choice of the geometric fibre. Let `X` and `X'` be pullbacks of
`X₀` along `Spec Ω → Spec k` and `Spec Ω' → Spec k` for two algebraic closures `Ω`, `Ω'`. Let
`L` be a system of sheaves of `𝒪`-modules on `X₀`, `j > 0`, and `Fj`, `Fj'` lifts of the
`j`-th power of the Frobenius of `X₀` that fix the structure maps `s`, `s'`. Then:

1. for every `i` the operators `frobeniusOperator i φ` and `frobeniusOperator i φ'` on
   `K ⊗ lim_n Hⁱ(X, pr^* L_n)` and `K ⊗ lim_n Hⁱ(X', pr'^* L_n)` are conjugate by a `K`-linear
   isomorphism;
2. for every isomorphism `e : Spec Ω' ≅ Spec Ω` over `Spec k`, every isomorphism `g : X' ≅ X`
   with `g ≫ pr = pr'` and `g ≫ s = s' ≫ e`, and fixed points `y'` of `Fj'` and `y` of `Fj` with
   `y' ≫ g = e ≫ y`, the local operators of the identity correspondence at `y` and at `y'` are
   conjugate in the same sense.

## Auxiliary results in this module

- `projectionComparisonIso L hp`: for `p : X' ⟶ X` with `p ≫ pr = pr'`, the isomorphism
  `(L ⋙ I[pr]) ⋙ I[p] ≅ L ⋙ I[pr']`. It is the Library comparison
  `projectionCoefficientSquareIso` for the square `p ≫ pr = pr' ≫ 𝟙 X₀`, followed by the
  identification of `(𝟙 X₀)^* L` with `L` from `inverseImageId`.
- `projectionComparisonIso_frobenius`: if moreover `F' ≫ p = p ≫ F`, where `F`, `F'` lift the
  same power `j` of the Frobenius of `X₀`, this isomorphism carries the pulled back Frobenius
  structure `frobeniusCoefficientPullback hf φ` to the Frobenius structure of `pr'^* L`. The
  proof applies the Library result `frobeniusCoefficient_baseChange` with the same model on
  both sides (`k' = k`, `p₀ = 𝟙 X₀`). It then moves the identification `(𝟙 X₀)^* L ≅ L`
  across `frobeniusCoefficient` by naturality.
- `exists_specIso_algClosure`: two algebraic closures `Ω`, `Ω'` of `k` have isomorphic spectra
  over `Spec k`. This is `Spec` applied to the `k`-algebra isomorphism `IsAlgClosure.equiv`; its
  compatibility with the structure maps is `AlgEquiv.commutes`.

## Proof of the theorem

First, every isomorphism `g : X' ≅ X` with `g ≫ pr = pr'` and `g ≫ s = s' ≫ e` satisfies
`Fj' ≫ g = g ≫ Fj`. Both sides have the same composite with `pr`, by the lifting properties of
`Fj` and `Fj'`. They have the same composite with `s`, since `Fj ≫ s = s` and `Fj' ≫ s' = s'`.
Since `X` is a pullback, the two morphisms agree.

Part 2 follows from the transport lemma
`EtaleFrobeniusOperatorTransport.exists_localOperator_conj`, applied to `g`, `e`, `y`, `y'` and
`Ψ = projectionComparisonIso L (g ≫ pr = pr')`; `projectionComparisonIso_frobenius` gives its
hypothesis on `Ψ`.

Part 1 needs an isomorphism of the two squares. `exists_specIso_algClosure` gives
`e : Spec Ω' ≅ Spec Ω` over `Spec k`. Composing `s'` with `e` turns the square of `X'` into a
pullback square over `Spec Ω → Spec k` (`IsPullback.of_iso`). The canonical isomorphism of two
pullbacks of the same cospan (`IsPullback.isoIsPullback`) gives `g : X' ≅ X` with
`g ≫ pr = pr'` and `g ≫ s = s' ≫ e`. The transport lemma
`EtaleFrobeniusOperatorTransport.exists_frobeniusOperator_conj` applied to `g` and the same `Ψ`
then gives the conjugacy in every degree `i`.

The proof uses no finiteness of the systems and no hypothesis on the scheme `X₀` beyond the two
pullback squares.
