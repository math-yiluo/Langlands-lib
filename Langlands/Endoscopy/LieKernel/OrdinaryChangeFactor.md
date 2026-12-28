# Constructing a new splitting invariant

`TransferFactor.ADataChange.change_by_norm_signs` is derived from the splitting cocycle comparison in `TransferFactor.ADataChangeSplitting` and the orbit pairing in `OrdinaryChangeNorm`. Fix the maximal torus and the simply connected cover, a root datum for the torus with its Galois root pairing, and a character `sT` that is trivial on a coroot precisely when the corresponding root lies in `RH`. Given a witness of `IsDeltaIValue` for `A` with value `v` and new a-data `A'`, the lemma constructs a witness for `A'` with value

\[
 v\prod_{O\text{ symmetric in }R\setminus R_H}
  \mathrm{sign}_{O}\bigl(A'(\alpha_O)/A(\alpha_O)\bigr).
\]

Here `R` is the root set of the chosen torus and the signs use the norm test in `NormSigns.product`.

Use the conjugating isomorphism of the given splitting invariant to transport the root indices. The pulled-back root values prescribe the new scalars on the cover because the transported root map is injective. Extend that function by 1 elsewhere. Multiply the given cocycle by the change cocycle for the ratio family. The change of the root part of the splitting formula gives the required equality with the same remaining witnesses for each Galois element. Finally keep the original fixed dual character, transport its coroot test, and multiply the original Tate–Nakayama value by the one computed in `NormSigns.pairing`. This gives both existence and the stated value of the new splitting term.
