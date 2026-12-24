# Extending a single elliptic coordinate

This is an internal projection result for the three transfer systems
in [the packet comparison](LocalReferenceImage.md) for AGIKMS, §5.4,
Theorem 5.4.1. It uses the [Levi filtration](../SimultaneousTransfer/Filtration.md)
of the simultaneous image in Mœglin–Waldspurger I.4.11(i)–I.4.12.

For a datum \(e\), `TransferCoordinate.projected_iff_conditions`
characterizes the projection of simultaneous families onto \(e\).
Under the hypotheses below, a stable class belongs to this projection
if and only if it satisfies `Conditions`.

* It is fixed by the automorphisms at the top coordinate.
* Its relevant restrictions are fixed by the respective pair automorphisms.
* Repeated occurrences of the same pair have equal restrictions, with
  the quotient spaces identified along equality of the pair labels.
* All its irrelevant restrictions vanish.

The hypotheses are `SourceGrading`, `ProperLifting`, a `Comparison`
of transfer with constant terms, and `LeadingAt` for \(e\).
The last condition concerns a single datum. Whenever the restrictions
at higher degrees vanish, the current degree has stably cuspidal
restrictions. It must hold already on families satisfying compatibility
at \(e\) alone.

## Proof

`Diagram.CompatibleAt` records the equations at \(e\) in an extended
tuple with arbitrary entries away from \(e\) and its relevant pairs.
The four conditions allow such a tuple. At each proper pair occurring
in the restrictions, take the value from any occurrence. Consistency
ensures that it works for every occurrence. The top and proper labels
are disjoint by the filtration axioms.

In `Layers.exists_sub_belowAt`, take the highest remaining degree.
Use the indicated restrictions on pairs occurring at \(e\) and zero
on all other pairs of that degree. These values are fixed and stably
cuspidal. Proper lifting gives cuspidal classes at representative
Levis. The source grading lifts the resulting tuple to one source
class with all higher constant terms zero. Its extended transfer is
simultaneous. Subtracting it kills the current degree and preserves
compatibility at \(e\).

At the bottom, all proper restrictions at \(e\) vanish. Extending its
value by zero gives a simultaneous family. Adding back the subtracted
families proves `extend_at` since the degrees are bounded. The converse
follows by retaining just the equations at \(e\) of a simultaneous
family. In particular, the result does not assume prescribed values
at other elliptic coordinates that may share a proper pair with \(e\).
