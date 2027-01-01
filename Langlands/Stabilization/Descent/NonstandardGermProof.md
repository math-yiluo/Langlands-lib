# Proof of the germ criterion

`nonstandardGerm` proves [the local criterion](NonstandardGerm.md)
for matching stable orbital integrals near zero in a common parameter.
It is motivated by the correspondence of exponential pullbacks just
before (2) in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.9.7, p. 932. The transfer and pairing hypotheses
reflect VI.5.6 (4)–(5), p. 698. Here `nilDual` uses the algebraic dual
of the orbital quotient and imposes support by vanishing on tests
supported off the cone. The argument requires no identification of
this dual with a space of geometric distributions.

## The germ kernel and its annihilator

For a test supported off the nilpotent cone the parameter image of
its support is compact and avoids zero. On every row with parameter
outside this image the test vanishes on all second-side orbits. Hence its class
belongs to `germKernel`.

Conversely, take a representative $f$ of a class in this kernel.
Choose $\varepsilon>0$ so that $f$ has zero evaluation on every row
whose parameter $c$ satisfies $|c|<\varepsilon$. Take a smooth real
bump $b$ equal to one near zero and zero for $|c|\ge\varepsilon$.
For the second parameter $q$, multiply $f$ by $1-b\circ q$.
The cutoff hypothesis gives smoothness in the local test convention,
and the product retains compact support. Continuity of $q$ makes the
product vanish near each point of the nilpotent cone.

By `CommonParameter` each row has a value $c$. On every orbit in
the row the multiplier is the constant $1-b(c)$, so it factors out
of the orbital integrals and their finite sum. Inside the ball the
original evaluation is zero. On and outside the boundary the multiplier
is one. Thus every orbital evaluation is unchanged, and
[`orbitalQuotient`](../../Endoscopy/SimultaneousTransferQuotient.md)
gives equality of the classes. Consequently `germKernel` consists
exactly of classes represented by tests supported off the cone.
Taking annihilators gives `Data.germ_annihilator`.

## Matching and pairings

For $f,g$ as in the criterion, match $f$ on all rows by a test $w$.
Matching of $f,g$ near zero means $[w]-[g]$ belongs to the kernel.
Algebraic duality detects membership in a subspace by vanishing on
its annihilator, with no finite dimension hypothesis. The preceding
identification and surjectivity of $e$ give precisely the equality
of the pairings of $f$ and $g$. Indeed, `Data.NilIdentifies` gives
$d([f])=(ed)([w])$ for the full match, so the desired equality is
equivalent to $(ed)([w]-[g])=0$ for each $d$. This proves
`Data.matchesNear_iff`.

The cited volume is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
