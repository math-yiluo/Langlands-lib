# Branching and the exponent-zero step

`InitialPacketsStatement` supplies the `family` field of
[`InitialCut.Line`](InitialCut.md). It concerns the length-one blocks
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, Lemma 7.2.2, printed pp. 122–124. This is a derived
criterion for the induction and Jacquet calculations in that argument.

Fix a Jacquet table $T$, a [tower](InitialTower.md) $Q$ and a cuspidal
label $b$ of positive rank. All table occurrences must have standard
degree at most the cap of $Q$. Use the actual Jacquet counts $N$ and
actual induction counts $Q.A(b)$, identifying $N(b,1)$ with $T$'s
Jacquet operator at exponent zero. Assume finite induction there,
irreducibility and supercuspidality of the inducing general linear
model, an equivalent irreducible reflected model, the composition
series in [`ZeroSeries`](InitialZero.md) and the
[modulus and admissibility hypotheses](StarTableLift.md) at each
corresponding Levi.

`InitialPackets.Row` gives the weighted branching identity between two
paired packets. Source labels are occurrences in the spectrum. Target
labels are codes of specified occurrences with two extra copies of
$(b,1)$. The old pairing is injective, the target labels are distinct,
and generators from the old parameter are identified under the given
homomorphism of component groups. `InitialPackets.Inputs` asks for

* such a row at each eligible source whose raised degree fits the cap,
* such a row at each eligible target containing the two copies,
* recognition of the residual labels in the untwisted Jacquet module of
  each eligible occurrence as codes of table occurrences, and
* unitarizability of the indicated inductions from eligible occurrences
  in range.

Then every eligible occurrence gives `InitialCut.Full` on its family
and degree parity. This includes the commutator with coefficient two,
the restriction and multiplicity bounds in range, vanishing in the
absence of a pair, and removal of a pair with the same residual label
in the induction and Jacquet entries. The criterion leaves construction
of the rows and the recognition and analytic hypotheses as inputs.
