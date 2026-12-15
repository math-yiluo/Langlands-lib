# Restricting the expansion to a central character

`centralCharacterExpansionReduction` derives the algebraic expansion with
prescribed full central character from `CharacterGenerationStatement`. This
refines the use of generation at a fixed infinitesimal character in
Clozel–Delorme, *Le théorème de Paley-Wiener invariant pour les groupes de Lie
réductifs. II* (1990), §5.2, printed p. 212. Their application concerns compact
centre. The projection and the split-component calculation below are internal
arguments for the scope of the present statement.

## Selecting the compact central action

For the target character $\omega$, assign to each admissible finite-length
module its class if every $z\in Z(G)\cap K$ acts by $\omega(z)$. Assign zero
in all other cases. This assignment on modules is invariant under equivalence,
so `exists_addMonoidHom_factorSum` gives an additive endomorphism of the
Grothendieck group by summing the assignment over composition factors.

If the original module has compact central action given by $\omega'$, each
successive quotient has that action as well. Each factor is nonzero, so the
scalar actions agree there precisely when the two characters agree on
$Z(G)\cap K$. By `gkCompositionClass` the endomorphism therefore returns the
original class when the characters agree there and zero otherwise.

## Recovering the split action

For $T$ in the split Lie algebra, $1\otimes T$ is central in the complexified
Lie algebra. Its image in the enveloping algebra belongs to the centre, so the
specified infinitesimal character evaluates it to a scalar $c$. Transporting
this equality to the Harish-Chandra vectors and applying
`SplitGrowth.action_exp_smul_eq_of_scalar` at time one gives multiplication by
$\exp(c)$ under $\exp T$. A nonzero Harish-Chandra vector determines the
character value uniquely. Hence nonzero modules with common infinitesimal
character and scalar central actions agree on the split component.

Connected real points give inner type. The product decomposition writes each
central element as a zero-group element times a central split element. The
first factor is then central and lies in $K$ by
`mem_maximalCompact_of_mem_center`. Agreement on the two parts gives equality
of the full characters.

## Applying generation

The given irreducible admissible Hilbert representation has an irreducible
admissible Harish-Chandra module, hence one of finite length. Apply the
irreducible clause of generation. Every basic inducing representation has a
central character by the unitary Schur lemma, and `basicCentralCharacter`
provides one on normalized induction. Applying the additive endomorphism to
the class equality fixes the left side. On the right discard all terms whose
characters differ on the compact part and all zero modules, whose classes
vanish. The retained terms have the prescribed full character by the split
calculation. Reindexing this finite subtype by `Fin` gives the desired family
with its original integer coefficients.
