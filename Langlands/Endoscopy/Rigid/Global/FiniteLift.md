# Lifting compatible finite cohomology classes

`Tower.FiniteClasses.lift` constructs a section of `BandH2.finiteImages`.
This gives the surjectivity at the right of the exact sequence opening
Kaletha, *Global rigid inner forms*, §3.5, p. 37. The proof works directly
with continuous normalized factor sets on an exhaustive tower and does
not compute the kernel.

For two successive indices $i\le j$, write $p$ for the transition.
Let $c$ be a fixed representative at $i$ and $d$ any representative of
the desired class at $j$. Compatibility gives a continuous cochain $b$ with
$$
c(\sigma,\tau)b(\sigma\tau)=
b(\sigma)\,{}^\sigma b(\tau)\,p(d(\sigma,\tau)).
$$
At $(1,1)$ this forces $b(1)=1$. Choose a set section $s$ of $p$ by
`LevelPoints.transition_surjective`. Then $a(\sigma)=s(b(\sigma))/s(1)$
lifts $b$ and is normalized and continuous, since the coefficient groups
are discrete. `LevelCocycle.adjust` multiplies $d$ by the differential of
$a$. The cocycle equation for the differential follows by cancellation.
The adjusted representative has the same class as $d$ and projects
exactly to $c$, as proved in `LevelCocycle.lift_down`.

Start with a representative at stage zero and iterate this adjustment by
recursion. The successor equalities imply compatibility at every pair
of stages by composition. At each pair of Galois elements the resulting
sequence is a point of the tower limit. `Tower.restrict` transports these
points continuously to the full band. Checking the normalized cocycle
identities after projection proves that the resulting function is a
continuous factor set. Its class recovers the given family by
`Tower.FiniteClasses.finiteImages_lift`. This construction uses choices
and imposes no adelic condition.
