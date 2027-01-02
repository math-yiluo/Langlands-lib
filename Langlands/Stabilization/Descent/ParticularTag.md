# Comparison at the base torus position

`ParticularTagStatement` isolates the matrix calculation behind the
invariance of the projected element in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VII.5.2, pp. 815–816. It uses
the Weyl subgroup and the shift of the parameter change in VII.1.7,
pp. 763–764. The formulation with dual matrices and `Agree` is internal.

Use the frame `A` of the specified expansion and one family `P` of
`WeylPosition` representatives. `read` uses the identification of the
actual parameter coordinates with the frame. The action `pull` on dual
points is pullback by the inverse geometric conjugation. `galois` uses
the inverse Galois action on cocharacters. `Agree` compares characters on
all integral cocharacters fixed by the twist.

The hypotheses include the dual model with embedding `N.j`, the specified
lift of the twist, and rigidity of the maximal datum `M`. `Parent` requires
representatives of these Weyl and Galois actions inside `M`. At a base
position `a` for the family datum, `Child` requires representatives in
that datum, read after conjugation by `a.x`. They act by the indicated
Weyl subgroup and by the shift after Galois action. In the latter test one
may multiply on the left by an element of the same Weyl subgroup. Both
Weil tests use the given projection and keep the Weil element itself.
Existence of these normalizers is a separate geometric input.

The first conclusion compares `move` with `pull` for every torus character.
The second gives invariance of the restricted base character `a.s` under
the child Weyl subgroup and the shifted Galois action. To see the source
of these formulas, divide the shifted representative on the left by the
representative of its extra Weyl factor. Compare each resulting action
with the same action in the maximal datum. Their quotient in the ambient
dual group centralizes the embedded torus, hence belongs to that torus by
`IsDualEmbedding`. Rigidity makes the ambient dual centre trivial, so the
child elements commute with the positioned twisted element. The maximal
representatives commute with the lift. The resulting torus corrections are
ratios of a torus character and its twist, which evaluate to one on fixed
cocharacters. The same comparison with the maximal representative applies
to the matrix of `P w` for the first conclusion.
