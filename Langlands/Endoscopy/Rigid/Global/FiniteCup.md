# The finite cup product for the identity of the band

`Index.RatioCocycle.finiteClass` implements the geometric cup product in
the definition of the finite rigid class in Kaletha, *Global rigid inner
forms* (2018), §§3.2–3.3. In §3.2 the input to the Kummer boundary is a
representative of Tate's class $\alpha_3(E,S)$. In §3.3 the second input
to the cup product is $\Psi(\mathrm{id})$. Here the first input can be
any `RatioCocycle`. Identifying Tate's class and proving compatibility
as the level changes are separate arithmetic problems.

Let $Q=\operatorname{Gal}(E/F)$, $\pi\colon\Gamma_F\to Q$, and
$N$ be the exponent parameter. The values of $a(q,r)$ lie in
$\operatorname{Maps}(S_E,\bar F^\times)/\bar F^\times$. This is the
coefficient group obtained by allowing geometric units in the ratio
coordinates. The law

$$
\sigma a(q,r)\,a(\pi(\sigma),qr)
  =a(\pi(\sigma)q,r)\,a(\pi(\sigma),q)
$$

uses the absolute action on the left. In particular it makes sense
without extending the finite group action to all geometric units.
The resulting cohomology class is taken over the absolute Galois group.

`RatioCocycle.lift` takes $N$-th roots, with $k(1,r)=1$.
`RatioLift.finiteCup` pairs $dk$ with the translated identity cycle by
`KummerLift.cup`. Local constancy of $\pi$ and of the orbit maps on
place ratios gives continuity. The covering condition at $1\in Q$
supplies a reference place at every admissible level. Changing that
place preserves the cocycle itself by `identityPairing_change`.

For a finite comparison cochain $t$ relating $a$ and $a'$, choose
$N$-th roots of $t$ in the same group of ratios. `KummerLift.Change`
then gives a continuous one-cochain comparing the two cup products.
Passing to `LevelH2` proves `finiteClass_congr`. When only the chosen
roots differ, the constant comparison at $1$ suffices, giving
`finiteClass_eq` for any normalized lift and any reference place.
