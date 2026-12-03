# Containment of split tori by integral conjugacy

In Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition 9.3.11(1) (printed p. 337, PDF p. 368), the schematic closure
of the split torus lies in the full model of the segment \([x,y]\).
The argument compares tori in the special fibre of that model.
The authors' *Corrections and additions* of 1 November 2024 (PDF p. 39)
refer to Proposition 8.2.1(1), (5) for the conjugation step and to
Proposition 9.3.5(1) for the apartment of the resulting torus.

The singleton adaptation uses UR 4 to recover the full model over the
maximal unramified field and applies the integral conjugacy result in the
neutral singleton model. [UnitFixedFiniteApartment](UnitFixedFiniteApartment.md)

`UnitFixedIntegralTorusData.exists_integral_conjugate_factor` uses two
closed integral split tori, the second maximal split in the special fibre.
The proof extends the first reduction to a maximal split torus, conjugates
the second reduction to that torus, and lifts the resulting map between
the original split sources by the character lattice. The Henselian
transporter for these two maps lifts the conjugator. Passing to the
generic fibre gives an integral point and the containment morphism
between the original generic tori.
