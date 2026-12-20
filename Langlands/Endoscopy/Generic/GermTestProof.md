# Realization of the regular test from two local character germs

`Langlands.Endoscopy.Generic.germTest` proves
[`GermTestStatement`](GermTest.md) at its full universe parameters. This is
the passage from the two local character germs to the regular comparison in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets*, arXiv:2410.13504v3, §D.3, pp. 183–185. The proof
combines three theorems of the Library:

* `Tempered.germDilation`, which proves `GermDilationStatement`
  (module `Langlands.Endoscopy.Tempered.GermDilationProof`);
* `Tempered.orbitalSeparation`, which proves `OrbitalSeparationStatement`
  (module `Langlands.Endoscopy.Tempered.OrbitalSeparationProof`);
* `Tempered.ordinaryCoefficient`, which proves `OrdinaryCoefficientStatement`
  (module `Langlands.Endoscopy.Tempered.OrdinaryCoefficientProof`).

In `GermTestStatement` the field $F$ and the spaces $Y$ of the two germs lie
in `Type`, so the universe parameters of these three statements for the field
and for $Y$ are instantiated at zero. The remaining parameters are those of
the source data $(G,I,\pi,O,K)$ and of the target data $(H,J,\sigma,P,K')$,
together with the universes of the finite groups of conjugating
representatives in `CommonPhase`, taken from the source and target
`AtOrbit` hypotheses.

Let $D$ be a `GermComparison`, with source germ $A$ on $G$, target germ $B$
on $H$ and common scalars $t_n\to0$. The proof produces charts $C$ and $C'$
and checks the seven fields of `GermComparison.Realized`.

**Charts and expansions.** Apply `germDilation` to the source germ: its
symmetric nondegenerate form, the Haar measure $dY$, the chart $e$ with
$e(0)=1$, the scalars $t_n$, the square homogeneity of the regular and lower
distributions and the local expansion `A.germ` are exactly its hypotheses. It
returns charts $C_n$ that eventually transport the normalized square dilation
of every test, whose supports eventually lie in every neighbourhood of the
identity, and for which the expansion `A.expansion t C` (the germ evaluated
by `CharacterGerm.onCharts`) satisfies `Expands`. These are the fields
`scaled` and `expands`. The same application to the target germ $B$, with the
measure $\nu$ and the family $\sigma$, gives $C'$ and the fields `scaled'` and
`expands'`.

**Independence.** Unpack `D.orbital`: continuity of the action of $G$ on the
source space, the measurable structures and measures $\nu_a$ on the
stabilizer quotients, finiteness of their pushforwards on compact sets,
disjointness of the orbits of the chosen points $x_a$, $\nu_a\neq0$, and the
identification of each regular distribution with the orbital integral at
$x_a$. With the sigma-compactness of $G$ these are the hypotheses of
`orbitalSeparation`, which gives the linear independence of the regular
distributions composed with the Fourier transform `pairingFourierSB`. That
transform is by definition the Fourier transform of `A.expansion t C`, so
this is the field `independent`.

**Regular coefficients.** The auxiliary lemma `coefficient` unpacks
`AtOrbit` at an orbit $a$: the point $x_a$ lies outside the supports of the
other regular distributions and of all lower distributions, the lattice data
`WhittakerLattices` hold, and every nonzero $(U,\chi)$-equivariant linear form
on each $\pi_i$ spans the space of such forms. Together with the chart
conditions $0\in e.\mathrm{source}$, $e(0)=1$, the local expansion and the
two homogeneities of the germ, and the regularity and right invariance of the
Haar measure, these are the hypotheses of `ordinaryCoefficient`. It gives
that the coefficient of $\pi_i$ at $a$ is $1$ when $\pi_i$ has a nonzero
$(U,\chi)$-equivariant linear form and $0$ otherwise. Applied to `D.source`
at the orbit $r_0$ this is the field `whittaker`; applied to `D.target a` for
each target orbit $a$, with the target Whittaker data, it is `whittaker'`.
