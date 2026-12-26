# Shalika germs at the identity

`UnipotentGermLaws` states the implications used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.1.3, p. 318,
and III.1.5, p. 320. They concern the untwisted case with a fixed system
of functions. The statement applies to rows with the specified expansions
and support properties. Each centre, including every intermediate target,
has semisimple fibre $\{1\}$, so its supported distributions are unipotent.
The germs use the equisingular domain of II.2.4–7 and the lemmas of
II.2.8–9, pp. 271–273. In particular, the conclusion for III.1.5 compares
the representatives on this domain. It makes no assertion about their
extensions to other distributions.

The first clause identifies the stable unipotent source with the space
defined by regular orbital germs at the identity parameter. It also
gives a localization result. `EquisingularSaturation` requires that each
equisingular rational class lie in a semisimple parameter fibre which
is itself an equisingular stable class. Given this geometric hypothesis,
every stable distribution in the sum over equisingular rational classes
is a sum of stable distributions over such stable classes.

The integral hypotheses are the regular assertions recalled in III.1.1,
the equisingular expansions used in II.2.10 and the assertions on
unipotent inputs of III.1.2(iii) and III.1.4(iii). The latter give
stability for the indicated stable inputs and agreement for the ordinary
and descended rows. `UnipotentStability` and `UnipotentAgreement` restrict
the corresponding induction assertions on the larger Levis to unipotent
inputs. For the lower germs on smaller triplets one uses the selected
families in `StableGermAssertion` and `GermPairAssertion`.

With the supplied developments of II.2.5–6, the endoscopic and ordinary
germs agree near the identity and take values in the ambient unipotent
space. Under saturation, the stable germ takes stable unipotent values
on stable equisingular inputs near the identity. Both conclusions apply
on a single neighborhood for all tests, using the local finiteness data
in `GermCentre`.
