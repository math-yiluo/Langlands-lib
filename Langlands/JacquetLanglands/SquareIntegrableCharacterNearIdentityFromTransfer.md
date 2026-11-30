# Character constancy near the identity for square-integrable representations, from transfer

Module `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityFromTransfer`. It
proves two implications between propositions of the Library, all in the namespace
`Langlands.JacquetLanglands`:

- `squareIntegrableCharacterNearIdentity_of_ellipticCharacterNearOne`:
  `EllipticCharacterNearOneStatement.{u, uV} → SquareIntegrableCharacterNearIdentityStatement.{u, uV}`;
- `squareIntegrableCharacterNearIdentityFromTransfer`, a proof of the `Prop`-valued
  `SquareIntegrableCharacterNearIdentityFromTransferStatement.{u, uV}`, which is by definition
  `SquareIntegrableTransferExistenceStatement.{u, uV, 0} → SquareIntegrableCharacterNearIdentityStatement.{u, uV}`.

Neither premise is proved in this module.

## The three propositions

- `SquareIntegrableCharacterNearIdentityStatement.{u, uV}` (module
  `Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement`): for a
  nonarchimedean local field `F : Type u` of characteristic zero, `0 < n`, and an irreducible
  admissible representation `π` of `GL_n(F)` on `V : Type uV` with `IsSquareIntegrable π`, there
  are `c ≠ 0` and a neighbourhood `U` of `1` with `HasCharacterValue π hπ γ c` at every regular
  elliptic `γ ∈ U`.
- `EllipticCharacterNearOneStatement.{u, uV}` (module
  `Langlands.JacquetLanglands.EllipticCharacterNearOneStatement`): the same conclusion for every
  `n` and every irreducible admissible `π` with `IsEssentiallySquareIntegrable π`.
- `SquareIntegrableTransferExistenceStatement.{u, uV, uW}` (module
  `Langlands.JacquetLanglands.CorrespondenceInputs.SquareIntegrableTransfer`): for every
  finite-dimensional central division algebra `D` over `F` with its module topology and every
  `n` with `Module.finrank F D = n ^ 2`, every irreducible smooth representation of `GL_n(F)` on
  a space in `Type uV` that is square-integrable modulo the centre has a smooth representation
  of `Dˣ` on a space in `Type uW` forming a Jacquet–Langlands pair with it
  (`IsJacquetLanglandsSmoothPair`). It is used here at `uW = 0`.

## Proofs

For the first implication, take `F`, `n` with `0 < n`, and `π` irreducible, admissible and
square-integrable modulo the centre. By `IsSquareIntegrable.isEssentiallySquareIntegrable`
(module `Langlands.JacquetLanglands.EssentiallySquareIntegrable`), `π` is essentially
square-integrable, with exponent `s = 0`. The premise applied to `F`, `n` and `π` gives the
constant `c`, the neighbourhood `U` and the character values. The two propositions take the
same topological instances on `GL_n(F)` and the same admissibility proof `hπ`, so the
conclusion of the premise is the required one. The hypothesis `0 < n` is not used.

The second implication composes the first with `ellipticCharacterNearOneFromTransfer` (module
`Langlands.JacquetLanglands.EllipticCharacterNearOneFromTransfer`), which proves
`SquareIntegrableTransferExistenceStatement.{u, uV, 0} → EllipticCharacterNearOneStatement.{u, uV}`.

## Origin

Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique
non nulle*, Mém. Soc. Math. Fr. 124 (2011), II.6.7 (printed p. 123), write that the character
function of a discrete series of `GL_n` over a local field is a nonzero constant near `1` on
the regular elliptic set, and that this is known for example from the Jacquet–Langlands
correspondence. The second implication is that derivation for representations that are
square-integrable modulo the centre, over a local field of characteristic zero: its premise is
the direction from `GL_n(F)` to `Dˣ` of the correspondence (Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, 1984, Théorème principal, printed
p. 34), restricted to representations with unitary central character.
