# Nonvanishing on translates of a wall

Fix a normal $v$ and use the linear identification $e$ to translate the
torus by forms annihilating $v$. A phase on the normal line stays fixed.
A `TransverseFactor` is continuous, nonzero on the given dense set $S$,
and analytic and not identically zero in the translation variable from
every starting point. `Transverse` means a quotient on $S$ of two such
factors. These auxiliary conditions allow testing a quotient at a fixed
normal phase even if the corresponding fiber misses $S$.

The factors are closed under products. Otherwise one restriction would
vanish on a neighborhood where the other is nonzero, and analytic
uniqueness would force it to vanish identically. The quotient condition
therefore passes to products and inverses.

`transverse_phase` treats a quotient attached to a lattice vector off
the normal line, or to the zero vector. In the former case a linear form
vanishing on $v$ can be rescaled to move the phase to its value at any
chosen point of $S$. Polynomial evaluation is analytic in this translation
parameter. In the latter case both factors are constant. Separately,
`phase_exists` realizes every unit complex number as the phase of a
nonzero lattice vector by rescaling a linear form.
