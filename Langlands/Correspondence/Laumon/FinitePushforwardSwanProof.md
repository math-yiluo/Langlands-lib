# Swan conductors under a finite direct image of curves: proof

Module `Langlands.Correspondence.Laumon.FinitePushforwardSwanProof`, namespace
`Langlands.Henniart.Laumon`.

## Statement

`finitePushforwardSwan : FinitePushforwardSwanStatement.{u}` proves the Swan clause of the
conductor formula for a finite direct image, stated in
`Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`
([statement](FinitePushforwardConductorReduction.md)). Let `f : Y → X` be a finite morphism of
smooth integral curves over a finite field `k` with separable extension of function fields, `ℓ`
a prime invertible in `k`, `K` a bounded constructible `ℓ`-adic complex on `Y` and `x` a closed
point of `X`. Then

`deg x · s_x(f_! K) = Σ_{y ↦ x} deg y · (s_y(K) + (δ_y + 1 − e_y) r(K))`,

where `s` is the signed sum of Swan conductors of the cohomology sheaves (`localSwanTerm`),
`r(K)` the generic rank (`genericRank`), `δ_y` the different exponent
(`curveDifferentExponent`), `e_y` the ramification index, `deg` the degree over `k`, and the
sum runs over the closed points `y` of `Y` above `x`. Since `f` is finite, `f_!` is also the
direct image `f_*` of the statement's docstring; the Lean statement uses
`boundedConstructibleLowerShriek`.

This is the degree-weighted ℓ-adic version of the Swan comparison in the proof of Lemme 1 of
M. Raynaud, Séminaire Bourbaki 286 (1965), §4, p. 134. The correction `δ_y + 1 − e_y` comes
from Serre's conductor induction formula (*Local Fields*, VI §2, Proposition 4 and its
corollary, printed pp. 101–102) after the tame contribution is subtracted.

## Proof

The theorem applies `finitePushforwardSwan_of_inputs`
([reduction](FinitePushforwardSwanReduction.md)), which proves
`FinitePushforwardSwanStatement.{u}` from three statements, to three theorems of the Library.

- `localTermsStatement : LocalTermsStatement.{u}` (module
  `Langlands.Correspondence.Laumon.LocalTermsProof`, [proof](LocalTermsProof.md)): the local
  terms of Laumon 1987, (2.2.1), are finite sums, every cohomology sheaf of a constructible
  complex is lisse on a nonempty open, and its Swan conductor at a closed point is
  `completionSwan` for every completion choice.
- `finitePushforwardGenericMonodromy : FinitePushforwardGenericMonodromyStatement.{u}` (module
  `Langlands.Correspondence.Laumon.FinitePushforwardMonodromyProof`,
  [proof](FinitePushforwardMonodromyProof.md)): the generic monodromy of `𝓗^i(f_! K)` is
  induced from that of `𝓗^i(K)` along `galoisTransportHom τ hτ`.
- `inducedCompletionSwan : InducedCompletionSwanStatement.{u, u + 1}` (module
  `Langlands.Correspondence.Laumon.InducedCompletionSwanProof`,
  [proof](InducedCompletionSwanProof.md)), used at the coefficient universe `u + 1` of the
  generic monodromies: for a continuous `ℓ`-adic representation `A` of `Gal(K(Y)^sep/K(Y))`
  defined over a finite extension of `ℚ_ℓ`,
  `deg x · sw_x(Ind A) = Σ_{y ↦ x} deg y · (sw_y(A) + (δ_y + 1 − e_y) dim A)`.

The reduction, in module `Langlands.Correspondence.Laumon.FinitePushforwardSwanReduction`,
proves the formula for each cohomology sheaf `𝓗^i` by passing from Swan conductors of lisse
sheaves to Swan conductors of the restricted generic monodromy, replacing the generic monodromy
of `𝓗^i(f_! K)` by the induced representation and applying the comparison for induced
representations. It then sums over the finitely many degrees `i` with signs.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.2.1), pp. 155–156 (the local terms `s_x` and `r(K)`).
- M. Raynaud, *Caractéristique d'Euler–Poincaré d'un faisceau et cohomologie des variétés
  abéliennes*, Séminaire Bourbaki 286 (1965), §4, proof of Lemme 1, p. 134.
- J.-P. Serre, *Local Fields*, VI §2, Proposition 4 and its corollary, printed pp. 101–102.
