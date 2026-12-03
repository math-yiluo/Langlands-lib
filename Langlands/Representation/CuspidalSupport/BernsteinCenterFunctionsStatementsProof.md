# Bernstein centre functions and central idempotents

The theorem `Langlands.CuspidalSupport.bernsteinCenterFunctionsStatements`
proves `Langlands.CuspidalSupport.BernsteinCenterFunctionsStatements.{uF, uV}`.
The field and representation universe parameters `uF` and `uV` are independent.
[Combined statement](BernsteinCenterFunctionsStatements.md)

The proof instantiates the three component theorems at `uF, uV` and
combines them with the conjunction constructor `⟨_, _, _⟩`.

- `bernsteinBlockCenterFunctions` places each induced twist in its Bernstein
  block and identifies the block centre by a ring isomorphism with the regular
  functions on the Levi's unramified characters that are constant on
  association classes. Evaluation gives the scalar action on the induced
  twist. [Block centre proof](BernsteinBlockCenterFunctionsProof.md)
- `bernsteinCenterFunctions` gives a componentwise polynomial function on
  `Ω(G)` from the scalar actions of each central element. These actions
  determine the central element, and every such function arises.
  [Whole centre proof](BernsteinCenterFunctionsProof.md)
- `bernsteinCentralIdempotentFunction` shows that a central element acts as
  the identity on a given block and as zero on the other blocks exactly when
  its scalar action is the characteristic function of the given component.
  [Central idempotent proof](BernsteinCentralIdempotentFunctionProof.md)

## Source

David Renard, *Représentations des groupes réductifs p-adiques*, French edition
dated 9 July 2026, VI.10.4, Theorem and Remarks 1–2, printed p. 212
(PDF p. 218). Literature ID `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
