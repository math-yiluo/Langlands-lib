# A topological generator of tame inertia with prescribed rotation

`Langlands.Ngo.Local.tameGenerator` proves `TameGeneratorStatement` from
[TameQuotient](TameQuotient.md). Write \(F=k((t))\), \(E=F^{\rm sep}\)
and \(G=\operatorname{Gal}(E/F)\), where \(k\) is algebraically closed.
A level is a positive integer whose image in \(k\) is nonzero. Let
\(R_n=\{x\in E:x^n=t\}\) and let \(q\) be `tameProjection k`, the quotient
by the subgroup fixing every \(R_n\) pointwise.

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), uses cyclicity of the finite monodromy image after
(3.7.3) on printed p. 47 and chooses a topological generator in §5.7 on
printed p. 102. The source is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The prescription at level \(m\) is a refinement of this choice for the
Kummer quotient. Factorization of a monodromy representation through the
quotient is a separate question.

## Rotations and restriction

The map \(x\mapsto x^n\) is surjective on \(E\) by separable closedness
and invertibility of \(n\). For \(x,y\in R_n\), the quotient \(y/x\)
is defined since \(t\ne 0\). It is an \(n\)-th root of unity, hence a
power of the image of any primitive \(n\)-th root \(\xi\in k\).
Every element of \(G\) fixes these constants. Thus if it acts by a
constant multiplier on one \(x\in R_n\), it acts by the same multiplier
on all of \(R_n\) (`radical_orbit` and `acts_of_one`).

The Eisenstein theorem `PowerSeries.irreducible_X_pow_sub_C_X_of_ne_zero`
from `WeilConjectures.FieldTheory.TameLaurentSeries` makes \(X^n-t\)
the minimal polynomial of \(x\) over \(F\). Since \(\xi x\) is another
root and \(E/F\) is normal, `minpoly.exists_algEquiv_of_root'` gives
an element of \(G\) realizing \(x\mapsto\xi x\). This proves
`exists_rotation`. If \(d\mid n\), every \(x\in R_d\) has the form
\(y^{n/d}\) with \(y\in R_n\), by taking an \((n/d)\)-th root in \(E\).
The induced multiplier at level \(d\) is \(\xi^{n/d}\), primitive of
order \(d\) (`lift_radical` and `restrict_rotation`).

## Prescribing the multiplier

For \(m\mid N\), choose a primitive \(N\)-th root \(\omega\in k\).
Write the prescribed primitive \(m\)-th root as
\(\zeta=(\omega^{N/m})^a\) with \(a\) coprime to \(m\).
`ZMod.unitsMap_surjective` lifts this exponent to a unit \(b\) modulo
\(N\). Then \(\omega^b\) is primitive of order \(N\) and its
\((N/m)\)-th power is \(\zeta\) (`lift_primitive`). In particular,
using \(N=mn\) realizes the prescription at \(m\) together with a
primitive rotation at any one level \(n\).

Evaluation at each element of \(E\) is locally constant in the Krull
topology, since the point stabilizer is open. Specifying the action on
\(R_n\) therefore gives a closed condition, and requiring a primitive
rotation there gives a finite union of closed conditions. Inside the
closed set of elements acting by \(\zeta\) at \(m\), these nonempty
closed sets are directed under reverse inclusion. The condition at
\(ab\) implies those at both \(a\) and \(b\) by restriction.
Compactness of \(G\) gives a single \(\sigma\) satisfying all conditions
(`all_levels`). Restriction at \(m\) also gives the required action at
every divisor of \(m\).

## Density

Fix \(\delta\in G\). At any one level \(n\), the primitive rotation
of \(\sigma\) has a power carrying a chosen \(x\in R_n\) to \(\delta x\).
The same power agrees with \(\delta\) on every element of \(R_n\)
(`match_power`). Apply `all_levels` again, now inside the closed set
\(q^{-1}(\overline{\langle q(\sigma)\rangle})\). It contains all powers
of \(\sigma\), and agreement with \(\delta\) at a level is closed and
descends to divisors. We obtain \(\tau\) in this set agreeing with
\(\delta\) at all levels. Thus \(\delta^{-1}\tau\) belongs to
`wildInertia k` by definition. Consequently \(q(\delta)=q(\tau)\)
belongs to the closure of the cyclic subgroup. Surjectivity of \(q\)
proves density.
