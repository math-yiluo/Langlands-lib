# The finite decomposition of unitary tempered induction

`Langlands.RealReductive.TemperedInductionDecompositionStatement` states S5.4
for a linear real reductive group with `IsConnectedRealPoints`. The inducing
representation is irreducible and tempered on the zero Levi `M`, and the
exponent on `𝔞` is imaginary. Temperedness refers to the Haar measures on the
respective zero groups. For this class the zero Levi is its own zero group,
so the inducing representation is unitary on `M`.

The conclusion gives finitely many Hilbert representations with
complex-linear isometric equivariant inclusions into the induced
representation. Their ranges are mutually orthogonal and their sum is
the whole Hilbert space. Each summand is irreducible and tempered. One
group central character acts by scalars on the induced representation and
all its summands. One infinitesimal character acts by scalars on their
Harish-Chandra modules, identified by `GKModule.IsOfHilbertRepresentation`.

Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs. II* (1990), §2.1, printed p. 198, describes this
decomposition for `𝐆(ℝ)`. Knapp, *Representation Theory of Semisimple
Groups* (1986), §VII.11, printed p. 198, property (2), gives temperedness
under unitary induction. The finite-length route uses the admissible
Harish-Chandra module with one infinitesimal character. Wallach, *Real
Reductive Groups I* (1988), 3.4.9 and the proof of 3.4.10, printed p. 85,
give analytic vectors and invariance of the closures of their
submodules. Theorem 3.4.12, p. 86, identifies irreducibility with
infinitesimal irreducibility in the admissible setting.
