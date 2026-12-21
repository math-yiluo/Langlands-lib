# Matching the cross-block commutator

Fix a block $i$ of size $m$ and put $d=2c+1$ and $e=md-1$. Assume $\gcd(n,e)=1$. For Bézout coefficients $a,b$ such that $an+be=1$, `blockCommutatorExponent` is $db$. Thus for every element $u$ of exponent dividing $n$,
$$
(u^{db})^e=u^d.
$$
This is `blockCommutatorExponent_spec`.

Let $g$ lie in a distinct block $j$ and $h$ in block $i$. At any place, write $H$ for the KP place pairing. By `ambientCrossBlockCommutator`, lifts of $g,h$ in the ambient cover have commutator with coefficient $H(\det g,\det h)^d$. By `commutator_scalar_lift`, a scalar $t$ in block $i$ has commutator coefficient $H(t,\det h)^e$ against $h$. Both formulas pass from Bruhat coordinates by `placeBruhat`. For the second one, `placeBlockInclusion` preserves coefficients, and the cocycle ratio for commuting base points shows that the answer is independent of the chosen lifts.

`place_block_correction` takes $t=(\det g)^{db}$. Bimultiplicativity and the exponent identity make the commutators equal. As the integer $db$ is independent of the place, this choice is compatible with evaluating powers of an idele at every place.
