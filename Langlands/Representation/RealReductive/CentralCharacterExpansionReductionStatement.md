# The central character in the basic expansion

`CentralCharacterExpansionReductionStatement` assumes `CharacterGenerationStatement`
for the same group and universe parameters. For connected real points and an
irreducible admissible Hilbert representation with central character $\omega$,
it asks for a finite integral expansion of its Harish-Chandra class into basic
classes. The induced representations must have central character $\omega$ on
all of $Z(G)$, and the original and induced modules must share a single
infinitesimal character.

This is the algebraic part of `CharacterExpansionTraceStatement`. The motivation
is the use of integral generation at a fixed infinitesimal character in
Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
réductifs. II* (1990), §5.2, printed p. 212. That application concerns compact
centre. Here the desired refinement includes the split component, whose action
on nonzero modules is determined by the infinitesimal character through
exponentiation.
