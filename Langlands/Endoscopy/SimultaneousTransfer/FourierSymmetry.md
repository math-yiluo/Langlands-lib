# Symmetries in Fourier descent

This module gives linear criteria derived from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. I, I.4.12, pp. 98–100. The two uses are preservation of the source descent image described after (5) and the choice of invariant regular approximants using (7)–(8).

`RepeatedClasses.compatible` requires agreement across repeated labels under specified identifications of orbital quotients. Each component space can already include the individual stabilizer and support conditions. If the Fourier operators commute with the identifications and the gamma factors coincide across them, `preserve` proves that the componentwise transforms scaled by those factors still agree.

`GermAction` describes an action of a finite group on a stable orbital quotient, with a regular subspace and a linear Fourier operator. A filter on its regular indices specifies the notion of proximity. `germ` is the quotient by `Weighted.OrbitalGerm.vanishing`, and `germ_zero` says that the orbital evaluations eventually vanish. The fields require preservation of regularity and of zero germs under the group, and commutation with Fourier transformation.

`regularFixed` is the intersection of the regular subspace with the invariants. Given a fixed vector $x$ and a regular $b$ whose Fourier transform has the germ of $x$, `approximate` replaces $b$ by the representation average over the group. Every translate is regular. The difference between the Fourier transform of each translate and the translate of $x$ still has zero germ. Averaging those identities gives the required germ since averaging fixes $x$.

The criterion assumes a finite action, for instance through a finite quotient. It does not prove that a given geometric action factors this way, that a Fourier operator descends, or that a regular approximant exists before averaging.
