# Invariant clopen cutoffs on the twisted orbital quotient

The partition of unity in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, I.4.12, p. 100, motivates a construction on the source
side of the matching equations. It uses the character convention of I.2.4,
p. 34. The construction applies to any invariant clopen set, independently
of how a neighborhood of an elliptic semisimple stable class is chosen.

An `OrbitCut` for a twisted space is a clopen subset invariant under twisted
conjugation. Its indicator acts linearly on locally constant compactly
supported tests by `cut`. Clopenness gives local constancy and the new
support is contained in the original support. The cutting set itself need
not be compact.

For a point $p$ and subgroup of its centralizer, `weighted` computes the
new weighted orbital integrand. If the character is trivial on this
subgroup, evaluate on a representative of the quotient. Invariance makes
the indicator constant there with value $1_U(p)$. In the other case both
integrands vanish by the zero convention for `weightedOrbit`.

On a nonarchimedean rational twist, `normalized` applies this calculation
under the integral including the square root of the discriminant. For a
`Source` with convergent integrals the joint kernel of the normalized forms
is therefore preserved. The linear map `OrbitCut.project` is the induced
endomorphism of the quotient. Its value on the class of a test is the class
of its cutoff. For every regular index $p$ and quotient class $x$, `eval`
gives

$$
  I_p(\operatorname{project}_U x)=1_U(p) I_p(x).
$$

Applying this identity twice and using separation by the orbital forms
proves `idempotent`. Compatibility of particular clopens with endoscopic
matching and the existence of local matching germs are separate questions.
