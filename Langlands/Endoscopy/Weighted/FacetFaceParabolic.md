# Rational face parabolics

Let $J$ be a rational parabolic with roots $q$ and Levi roots $T$ in a
chart with roots $R$. Its Levi contains the initial Levi with roots $S$.
Fix a vector $h$ in the common flat vanishing on $S$.
`Inherited.Parabolic.faceRootParabolic` selects a rational parabolic with
Levi roots `faceLevi` and parabolic roots `faceRoots`. In particular the
roots in $q\setminus T$ remain in the radical, and on $T$ the signs of
$h$ determine the new parabolic and its Levi.

Waldspurger, *Endoscopie et changement de caractéristique : intégrales
orbitales pondérées*, Ann. Inst. Fourier 59 (2009), §2.1, pp. 1759–1760,
defines a parabolic subset by the roots pairing nonnegatively with an
invariant cocharacter. The roots pairing to zero form its Levi subsystem.
The relative splitting formulas in §4.7 (4)–(5), p. 1784, sum over the
parabolic subsets $\Sigma_{Q'}\in\mathcal F^Q(M)$ satisfying
$\Sigma_M\subseteq\Sigma_{Q'}\subseteq\Sigma_Q$. The same indices occur
in the proof of Lemma 5.1, §5.3 (1), p. 1786. Here $S$ corresponds to
$\Sigma_M$ and $q$ to $\Sigma_Q$. Given $J$ and the real point $h$, the
construction refines the direction of $J$ on $T$ to realize the index
of the face of $h$.

`exists_faceRootParabolic` supplies the parabolic and Levi together with
a rational apartment cocharacter realizing their dynamic subgroups.
`Transport.exists_integral_direction` first gives a transport-invariant
integral form matching the signs of $h$. The refinement lemma
`exists_faceDirection` combines it with the direction of $J$.
`Chart.Realizes.exists_inApartment` realizes the combined form over the
ground field. Because $h$ vanishes on $S$, the new Levi roots still
contain $S$. Now `RootParabolic.exists_of_inApartment` supplies the
required subgroup inclusions and Lie supports.

The theorem `faceParabolic_of` deduces `FaceParabolicStatement` under
`SubsystemChartStatement`, `SubsystemTransportStatement` and
`LeviBaseStatement`. They are used by `RootParabolic.exists_parabolic`
to equip the new Levi with its restricted chart, transport and special
base. The construction works also when $h$ vanishes on all of $T$, so the
hypothesis of `FaceParabolicStatement` that some root vector of $T$ is
positive at $h$ is not used.

The first two hypotheses are proved in the Library: `subsystemChart`
(`Langlands.Endoscopy.Weighted.FacetSubsystemChartProof`) and
`subsystemTransportStatement`
(`Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof`).
`faceParabolic_of_leviBase` inserts them, so that `FaceParabolicStatement`
follows from `LeviBaseStatement` alone. This module does not prove
`LeviBaseStatement`.
