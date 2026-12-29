# Restriction to a reductive subgroup with the same torus

`Langlands.Endoscopy.Weighted.Facet.subsystemStatement` proves
`SubsystemStatement` from `FacetSubsystem`. Let the ambient chart \(C\) on
\(R\) realize the transport \(t\). Suppose \(j:H\to C.G\) satisfies
`Chart.Subsystem` for \(S\subseteq R\). Thus \(H\) is a closed connected
reductive subgroup containing the chart torus on geometric points, and the
image of \(dj\) consists exactly of the Lie vectors whose root coordinates
vanish outside \(S\).

The proof applies `subsystem_of_pieces` to three results. The key is to
use a single embedding for both the descent and the filtration comparisons.

1. `subsystemChart` gives a chart \(E\) on \(S\) and an isomorphism
   \(e:E.G\simeq H\). For \(i=j\circ e\) (in Lean, `e.hom ≫ j`),
   `Chart.Restricts` lifts ambient torus points preserving all character
   values. It also gives
   \[
     di\bigl(E.\mathrm{expand}(X,z)\bigr)
       = C.\mathrm{expand}(X,\widetilde z),
   \]
   where \(\widetilde z\) extends \(z\) by zero on \(R\setminus S\).
2. `subsystemTransportStatement` uses this compatibility and the realization
   of \(t\) to give a transport \(s\) realized by \(E\). It keeps the action
   on characters and restricts the root permutations, shifts and leading
   units of \(t\) to \(S\).
3. `subsystemLatticeStatement` uses the same `Chart.Restricts` proof for
   every pair of tame rational coordinate systems on \(C\) and \(E\).
   The rational differential preserves toral coordinates and extends root
   coordinates by zero. The omitted coordinates have valuation \(+\infty\),
   so both the weak and strict valuation inequalities there hold at every
   rational point and depth. The two ambient Lie lattices therefore pull
   back exactly to the corresponding lattices for \(E\). Reduction sends
   the omitted zeros to zero, giving the same extension rule for leading
   terms on the weak lattice.

The witnesses \(E,e,s\) thus satisfy all the comparisons simultaneously.
