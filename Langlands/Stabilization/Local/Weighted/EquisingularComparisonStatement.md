# Equisingular comparison and stability

`EquisingularComparisonLaws` combines three assertions for a twisted
Levi over a non-archimedean local field of characteristic zero.

1. Vanishing of the normalized stable sums on the ambient-regular part
   of the regular Levi locus implies vanishing on the whole regular locus.
   This detection assertion uses the measure compatibility in `StableSource`.
2. For a finite rank ordinary germ on these rows and any allowed neighborhood,
   every geometric distribution over the given semisimple set is the germ of
   a linear combination of nearby ambient-regular rows. For stable geometric
   distributions one may use stable rows and stable neighborhoods. This is
   the lifting used in Mœglin–Waldspurger, vol. 1, II.2.1(1), p. 260,
   II.2.2, pp. 261–262, and the examples in II.2.8–9, pp. 272–273.
3. With the equisingular germ identities in `EquisingularExpansion` as
   hypotheses, the two implications of II.2.10, pp. 273–274, follow.
   The hypothesis `EndoscopicWeightedIdentityRegular` of III.7.4(1),
   pp. 401–402, gives $I^{\tilde G,\mathcal E}_{\tilde M}=I^{\tilde G}_{\tilde M}$
   on all distributions over each rational equisingular semisimple class.
   In the quasi-split inner case, for each fixed system $B$, stability on
   stable distributions of ambient-regular support gives stability over
   every stable equisingular semisimple class.

The implications retain the dual Levi Haar line and the ambient test
Haar line. The regular comparison belongs to the global argument of
MW X.3.5 and X.7.7. The statement here assumes it explicitly and leaves
the analytic expansions and the identification of the local inputs with
the MW integrals as separate issues.
