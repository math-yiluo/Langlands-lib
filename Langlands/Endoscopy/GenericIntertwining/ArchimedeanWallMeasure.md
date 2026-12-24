# Haar measure on the same-Levi wall quotient

For refinements $Q$ and $P$ of $L$ by opposite parabolics $T$ and $T^{\mathrm{op}}$ of its zero Levi, with lift representative one, `Refines.quotientMeasure` is the image of a Haar measure on $N_T$ by `Refines.quotientHomeo`. The measure is finite on compact sets. `Refines.measureLaw` proves both changes of variables required in `WeylLift.MeasureLaw`.

* Right translation by $u\in N_Q$ corresponds to right multiplication by the projection of $u$ to $N_T$. Right invariance follows from unimodularity of the nilradical.
* For $l=m\exp Z$ in the target Levi, the splitting formulas place $l$ in the outer Levi. In the factorization of a representative into inner and outer radical factors, conjugation by $l$ preserves the outer radical and acts on the inner one by the conjugation in `Refines.jacobian`. Transport this inner conjugation along the homeomorphism. The transported map has the required action on every class and scales the measure by $\exp(\rho_P(w Z)-\rho_Q(Z))$ under pushforward.

These assertions hold for every choice of the initial Haar scale. They do not specify its numerical normalization.
