# Every irreducible supercuspidal representation contains a simple type

Module: `Langlands.BushnellKutzko.SupercuspidalSimpleTypeExistenceProof`.

`supercuspidalSimpleTypeExistence` proves `SupercuspidalSimpleTypeExistenceStatement`
(module `SupercuspidalSimpleTypeExistenceStatement`) at its three independent
universes: `uF` for the local field, `uπ` for the space of `π` and `uρ` for the
space of a type. Let `F` be a nonarchimedean local field, `n > 0`, `ψF` an
additive character of `F` satisfying `IsBKAdditiveCharacter` (trivial on the
maximal ideal, nontrivial on the valuation ring), and `π` a smooth complex
representation of `GL_n(F)` satisfying `GeneralLinear.supercuspidalProperty`.
Then `π` contains (`ContainsType`) a pair `(K, ρ)` with `IsGLSimpleType ψF ρ`.

## The proof

`GeneralLinear.supercuspidalProperty π` is the conjunction of `π.IsIrreducible`
and `GeneralLinear.IsSupercuspidal π.representation`, and the latter is the
conjunction of `IsAdmissible π.representation` with the vanishing condition: for
every `B : GeneralLinear.BlockShape n` with `B.parabolic F ≠ ⊤` and every
`g : GeneralLinear n F`, the coinvariants
`Jacquet.Coinvariants π.representation (B.conjugateUnipotent g)` are a
subsingleton. The proof destructures the hypothesis into these three parts and
argues by contradiction, supposing that `π` contains no simple type for `ψF`.

1. `splitTypeExistence` (module `SplitTypeExistenceProof`, BK93 (8.1.5)) applies
   to the irreducible `π` and this supposition, and gives a contained pair
   `(K, ρ)` with `IsGLSplitType ψF ρ` for the same `ψF`.
2. `IsGLSplitType ψF ρ` is by definition the disjunction of
   `IsGLPositiveLevelSplitType ψF ρ` and `IsGLZeroSecondLevelSplitType ψF ρ`.
   In the first case `positiveLevelSplitTypeJacquet` (module
   `PositiveLevelSplitTypeJacquetProof`, BK93 (8.2.5)(iv)), and in the second
   `zeroSecondLevelSplitTypeJacquet` (module `ZeroSecondLevelSplitTypeJacquetProof`,
   BK93 (8.3.3)), applies to the irreducible admissible `π` and the contained
   pair `(K, ρ)`. Either gives a block shape `B` with `B.parabolic F ≠ ⊤` and an
   element `g` for which `Jacquet.Coinvariants π.representation
   (B.conjugateUnipotent g)` is not a subsingleton.
3. The vanishing condition of `GeneralLinear.IsSupercuspidal` for the same `B`
   and `g` contradicts this.

The three input theorems enter at the universes `uF, uπ, uρ` of the target. No
other result is used, and the axioms are those of the input theorems.

This is the proof of the first assertion of (8.4.1) in the source: the Jacquet
modules of a supercuspidal representation vanish, so (8.2.5) and (8.3.3) exclude
split types, and (8.1.5) then gives a simple type.

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), Theorem (8.4.1), first assertion, and its proof, printed
p. 297 (PDF p. 309). Literature ID `bushnell-kutzko-1993-admissible-dual-gln`.
SHA-256 `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
