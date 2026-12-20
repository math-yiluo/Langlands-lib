# Passing the local parameter conditions to the pure grade

The pure grade of a classical reflection uses either an invariant space of
a tensor square or a signed tensor induction. These internal linear algebra
results implement two ways of verifying `Parameter.IsL` for such constructions.
They apply to the nonarchimedean source, including its Deligne $\mathrm{SL}_2$.
They require neither bounded image on the Weil group nor positive dimension.

`coordinateHom` writes a complex representation in coordinates specified by
a linear equivalence with $\mathbb C^k$. `coordinateHom_act` gives its action
on coordinate vectors. In `isL_of_embedding`, the coordinates of an invariant
subspace are embedded by an injective linear map $j$ intertwining the whole
source. Semisimplicity follows by restriction to the range of $j$. Choose a
linear retraction $p$. Each matrix and its inverse are obtained by putting
$p$ and $j$ on the two sides of the ambient matrix and its inverse. This
proves continuity in the topology on units. The same formula gives polynomial
entries on the Deligne factor by taking finite linear combinations.

`isL_of_squares` takes a homomorphism on the full source and a parameter
on a smaller Weil group whose image is open and contains every square.
The inclusion must be a topological embedding and the two actions must
agree on the smaller group times the Deligne factor. This gives algebraicity
immediately, and continuity at one suffices for the Weil homomorphism.

For semisimplicity, let $f$ be the operator at any Weil element. The
hypotheses give semisimplicity of $f^2$. Write $f=n+s$ using Jordan–Chevalley,
with nilpotent and semisimple parts that are polynomials in $f$. Then
$n(f+s)=f^2-s^2$ is nilpotent by the left side and semisimple by the right
side, hence zero. The operator $f+s=2f-n$ is a commuting nilpotent
perturbation of a unit, so $n=0$.

The motivation is the two kinds of pure factor in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3, §2.2, pp. 39–40,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The criteria here are derived directly from the definition in `Parameter.LocalGL`.
