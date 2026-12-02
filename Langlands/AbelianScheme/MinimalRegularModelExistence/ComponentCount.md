# Counting irreducible components

`nontrivialComponentCount` counts the irreducible components of a space that
contain two distinct points. On a Noetherian space these form a finite set.
It uses `Nat.card`, which is zero for an infinite subtype.

Let `f : X → Y` be a continuous closed surjection between Noetherian spaces
with `Y` quasi-sober. Each irreducible component of `Y` has a generic point.
Lift that point to `X` and take an irreducible component containing the lift.
Its image is closed and irreducible and contains the target component, so
maximality gives equality. For each target component with at least two points,
the chosen source component also has at least two points. This choice gives
an injection from the counted target components into the counted source
components. If a source component has at least two points and its image is a
singleton, it lies outside the range of this injection, so the count strictly
decreases.

The theorem `nontrivialComponentCount_lt_of_specializes` assumes additionally
that `X` is quasi-sober, T₀ and of Krull dimension at most one. For a strict
specialization `a ⤳ b`, the specialization order makes `a` maximal and `b`
minimal. Thus `a` is generic in a component, which contains both points, and
`b` is closed. If `f a = f b`, continuity shows that every point in that
component maps into the closure of `{f b}`. Closedness of `f` makes this
closure a singleton, giving the strict decrease.

The count adapts the termination argument in the Stacks Project, *Semistable
Reduction*, version ed88ff78 (`stacks-project-ed88ff78-semistable-reduction`,
SHA-256 `4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`),
Lemma 8.5, pp. 34–35. [Lemma 8.5](https://stacks.math.columbia.edu/tag/0CD9)
