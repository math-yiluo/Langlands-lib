# The realise congruence

Module `Hironaka.Resolution.Algebraic.Monomial.Geometric.RealizeCongr`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The file shows that the geometric Step 3 `PieceFamily.realize` is unchanged when a piece family is renumbered: same pieces and exponents, components re-indexed by a ρ strictly monotone on the live components, labels by a σ strictly monotone on the labels, and the nerve of the new family the image of the old one (`PieceFamily.Rel`).

`MonomialState.RunRel ρ σ D P L L' ρ' σ' D' P'` says that two runs proceed in lockstep from states related by `MonomialState.Rel ρ σ`: each centre of the run on P is the image of the corresponding centre on D under the current renumbering, which is extended to the new components and label at every blow-up. `step3_runRel` proves that Step 3 on two related states runs in lockstep, phase by phase, since the choice of centre is transported by the renumbering. `step3_rel` summarizes: there is ρ' agreeing with ρ on the initial components (and σ' with σ on the initial labels) with `(step3 P).2` the image of `(step3 D).2` under ρ', and the final states related by `Rel ρ' σ'`.

On the geometric side, `Agrees Φ D m` says that the counters, labels and exponents of Φ are those of the state D, and `PieceEq ρ Φ Φ'` that the piece of Φ' at ρ(c) is the piece of Φ at c for every live c. Then face sets, face ideals and (for ρ injective on live components) centres of image faces agree (`PieceEq.centerOf`), and both relations pass through a blow-up. `realizeAux_runRel` deduces by induction on `RunRel` that the two folds give the same blow-up sequence; the tails live over blow-ups at equal but not syntactically equal centres and are transported by the `cast` lemmas. `realize_congr_of_rel`: if `Φ.Rel ρ σ Φ'` and both are valid for (n, m), then `Φ.realize n m hV = Φ'.realize n m hV'`. No geometric hypothesis on X is needed.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Resolution/Algebraic/Monomial/Geometric/RealizeCongr.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
