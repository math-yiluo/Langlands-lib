# Local periods and the degree of a division algebra

For a central simple algebra `A` over a number field `F`, the definition
`finiteLocalBrauerPeriod A p` is the additive order of the class of `A` after
extension to the completion at the finite place `p`. If the completed algebra
is a positive-size matrix algebra over a central division algebra `D`, then
`finiteLocalBrauerPeriod_eq_of_matrix` identifies the period with the reduced
degree of `D`. Matrix stabilization leaves the Brauer class invariant, and the
local period–index theorem computes the order of the division class.

For a central division algebra over a totally complex `F`,
`division_reducedDegree_dvd_iff_finiteLocalBrauerPeriod_dvd` says that its
reduced degree divides a natural number `m` exactly when all finite local
periods divide `m`. By the global period–index theorem the first condition says
that `m` annihilates the global Brauer class. The second says that `m`
annihilates every finite localization of that class. A representative of the
multiple then splits at all finite places and at all complex places, so it
splits globally by `Langlands.Brauer.numberFieldBrauerSplitting`.

Consequently `exists_finiteLocalBrauerPeriod_not_dvd` finds a finite place
where any positive integer smaller than the global reduced degree fails the
local divisibility condition. This is the least-common-multiple argument in
Badulescu, *Global Jacquet–Langlands correspondence, multiplicity one and
classification of automorphic representations* (2008), Lemma 5.2, used for a
proper Levi block of the split group in the case `n = 1`.
