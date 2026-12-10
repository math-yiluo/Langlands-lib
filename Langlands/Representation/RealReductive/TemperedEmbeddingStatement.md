# Induction presentations of irreducible tempered representations

`Langlands.RealReductive.TemperedEmbeddingStatement` states both parts of S6.2
for a linear real reductive group with `IsConnectedRealPoints`. The input is
an irreducible Hilbert representation tempered on `⁰G`, measured using Haar
measure on `⁰G`. Each part produces a cuspidal parabolic pair, an inducing
representation of its zero Levi, an exponent, and an equivalence with the
corresponding normalized induced representation. The inducing data satisfy
`IsFineBasicData`.

In part (a) the input action is unitary on `G`. The equivalence is a
complex-linear isometry and the exponent is imaginary on all of `𝔞`.
Part (b) uses the scalar character `ω` of the input on `A_G`. It gives a
continuous complex-linear intertwining equivalence and specifies the real
part of the exponent. For `H ∈ 𝔞_G ⊆ 𝔞` the value is
`log ‖ω(exp H)‖`. On the trace-form orthogonal complement of `𝔞_G` in `𝔞`
the real part vanishes.

Clozel–Delorme, *Le théorème de Paley–Wiener invariant pour les groupes de
Lie réductifs. II* (1990), §2.1, printed pp. 198–199, give the induction
presentation of irreducible unitary tempered representations of `𝐆(ℝ)`,
using the fine nondegeneracy condition of p. 194. Knapp–Zuckerman,
*Classification of Irreducible Tempered Representations of Semisimple Groups*,
Part II (1982), Theorem 14.2, printed p. 483, gives the underlying
classification for connected linear semisimple groups. The passage to
part (b) uses the split central factorization `G = ⁰G × A_G`. Twisting by
the inverse of `|ω|`, extended trivially across `⁰G`, gives a unitary
action and preserves the coefficients on `⁰G`. Undoing that twist in the
induction presentation adds the real exponent of `|ω|`.
