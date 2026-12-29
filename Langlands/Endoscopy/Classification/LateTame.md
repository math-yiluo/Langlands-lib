# The order $q+1$ tame inertia quotient

Arthur, proof of Proposition 7.2.1, p. 398, uses the supply of distinct
tamely ramified self-dual Weil planes at places of large residue
characteristic. Mok, Proposition 8.3.1(ii)(b), p. 237 and proof on
p. 238, requires distinct tame characters at nonsplit places. The
following common local ingredient applies to the ordinary Weil group
and, by restriction to even degree, to the unramified quadratic case.

`LateTameStatement` asks for a `TameCocycle` on the Weil group defined
by the separable closure of any nonarchimedean local field $K$. Write
$q$ for the cardinality of its residue field and $d$ for the integer
degree normalized by geometric Frobenius. The group `weilWild` is the
preimage of absolute wild inertia. The locally constant function $\chi$
with values in the complex $(q+1)$-st roots of unity satisfies

$$\chi(vw)=\chi(v)\chi(w)^{(-1)^{d(v)}}.$$

On wild inertia the degree is zero and the function is trivial. There
are witnesses of degree one and of degree zero, the latter with value
of exact order $q+1$. In particular the restriction to even degree is a
character, and inertia already gives its full image.

This is a derived Kummer construction. Take the ratio of the conjugate
of a $(q+1)$-st root of a uniformizer to that root, and identify the
roots of unity with complex ones. The exponent is prime to the residue
characteristic. Inertia realizes every ratio by total ramification over
the maximal unramified extension. Arithmetic Frobenius acts by $q$ on
these roots, so both Frobenius conventions act by inversion. This gives
the local coordinate for varying characters. Formation of the Weil
representations, their signs and their global realization are separate.
