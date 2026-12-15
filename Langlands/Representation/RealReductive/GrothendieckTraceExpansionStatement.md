# Evaluating an integral relation on ordinary and covariant tests

`GrothendieckTraceExpansionStatement` isolates the trace step in
`CharacterExpansionTraceStatement`. Let `R` have inner type. Let `π` be
irreducible admissible and let the `πj j` be admissible, each with a
bound `C dim τ` for the multiplicities of irreducible compact types `τ`.
The constant may depend on `j`. Suppose their finite-length Harish-Chandra
modules `X` and `Y j`, specified up to equivalence, satisfy

\[
[X] = \sum_j a_j [Y_j], \qquad a_j\in\mathbb Z.
\]

All representations have the same central character `ωZ`, restricting to
`χ⁻¹` on the split component. The conclusion gives trace-class operators
and the identity `tr π(f) = ∑ j, a j • tr (πj j)(f)` for every ordinary
smooth compactly supported test and every Haar measure on the full group.
It gives the same conclusion for each `TestFunction R χ` and every Haar
measure on the zero group, integrating there. No regularity of the
infinitesimal character is assumed. The terms may be arbitrary realizations
with these bounds. For basic representations `inductionBasicStatement`
supplies both admissibility and the bound.

This implication combines trace additivity on the Grothendieck group with
`irreducibleTraceClass`, `globalCharacter` and `splitAverageTrace`. Its
motivation is Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour
les groupes de Lie réductifs. II* (1990), §5.2, printed p. 212, where the
compact-centre discussion uses integral expansions and linear forms on
`R(G)`. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992), printed p. 657, evaluates a standard-character
expansion at a pseudo-coefficient in the regular case for a similitude
group. The two test spaces and the general inner-type implication here
come from the Library results above.
