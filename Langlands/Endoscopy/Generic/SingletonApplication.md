# A finite singleton packet at a fixed Whittaker datum

`Langlands.Endoscopy.Generic.SingletonApplicationStatement` specializes
the principal comparison of `Singleton` to a packet `Q` of a tempered
parameter `φ` over the nonarchimedean local field $F$. It is a conditional
step towards Atobe, Gan, Ichino, Kaletha, Mínguez and Shin (AGIKMS),
Appendix D.1, Corollary D.1.3, p. 180. The conclusion is Conjecture D.1.1
for this packet and the specified Whittaker datum $w_0$. There is a unique
member admitting a nonzero functional for $(w_0.U,w_0.χ)$, and the trace
of its component representation is identically one.

## Two descriptions of the packet

Assume the connected packet has one member. Compare its component group
$S$ with the additive group $B$ via the isomorphism $e_0$. The characters
$η_i$ are precisely the pulled back traces of the component representations.
The map $q$ identifies $B$ with the image of the connected signs for the
ECR parameter $P$, with $P.sArthur=0$. Each full occurrence has a specified
connected label `res`, and its character restricts along $q$ to the
corresponding $η_i$. Either all characters of $B$ occur or all characters
of the full quotient occur. These are alternatives, so the second form
can be used without separately supplying surjectivity on $B$.

On the connected test $h$ of each matched pair, assume `RestrictsAt`.
The sum of the full characters over the fiber of $i$ is the index
$[G:G^\circ]$ times $T_i(h)$, where $T_i$ is the character distribution
of $Q.π_i$ with Haar measure $μ$. This formulation retains the factor two
for even orthogonal groups in the conventions of AGIKMS §§1.4–1.6,
pp. 18–23. The identifications and restriction hypotheses are inputs.
The statement does not construct an ECR decomposition of $φ$.

## Character comparison

Assume ECR1 and the twisted realization from `Singleton`, using an
irreducible admissible tempered representation of $\mathrm{GL}_{n+1}(E)$
with the specified involution over $F$, invariant character and extension.
The Haar measure on that group is $ν$. Require the twisted regular limit,
but on the connected side use `Tempered.Expands` for the actual packet
representations. Its chart and the regular distributions composed with
its Fourier map define the ordinary regular chart $A_0$.

Assume both independence conditions, adjoint tests, normalized chart
transfer, the twisted coefficient norm implication for a unit action on
Whittaker functionals, and the ordinary Whittaker indicator formula at
the selected index. These are the analytic hypotheses of the comparison
motivated by Varma, *On descent and the generic packet conjecture*,
Theorem 5.10, Corollary 5.32, Remark 5.33 and the proof of Theorem 6.15,
(6.1), pp. 137, 144, 146–149. Their validity for the principal transfer
is outside this statement. It uses neither A-LIR nor ECR2.
