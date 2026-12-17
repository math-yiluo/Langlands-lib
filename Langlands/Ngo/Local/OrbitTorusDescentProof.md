# Proof of descent of torus points

The theorem `orbitTorusDescent` proves
[`OrbitTorusDescentStatement`](OrbitTorusDescent.md). Let \(C\) have
dimension \(|W|\) over \(F\), with the translates of \(x:C\to L\) distinct
over the finite Galois extension \(L/F\). Suppose that \(\theta\) maps \(I\)
onto \(\operatorname{Gal}(L/F)\) and
\(\theta(i)x=x\circ\rho(\pi(i))\). Evaluation at \(x\) identifies the
equivariant points with the homomorphisms \(p:X\to L^\times\) satisfying
\[
  p(\tau(\pi(i))m)=\theta(i)(p(m)).
\]

Indeed, the value of a section on the branch
indexed by \(w\) at a character \(m\) is its value on the chosen branch at
\(\tau(w)m\). Thus equality on the chosen branch implies equality on the
entire orbit and `pointedOrbitDescent` gives injectivity. The monodromy
formula gives the required equivariance of the image.

Conversely form the tuple \(b_m(w)=p(\tau(w)m)\) for each \(m\). The
equivariance condition on \(p\) applied to \(\tau(w)m\) gives
\(\theta(i)b_m(w)=b_m(\pi(i)w)\). This is precisely the condition in
`pointedOrbitDescent` for descent to an element \(a_m\in C\). The identities
\(a_0=1\), \(a_{m+n}=a_m a_n\) and \(a_{\tau(w)m}=\rho(w)a_m\) can all be
checked after evaluation on the orbit. `MonoidHom.toHomUnits` gives the
homomorphism into the units, using \(a_{-m}\) for the inverse. The value at
the identity index recovers \(p(m)\).

For a compatible base ring \(R\), the map `orbitGeneric` injects sections
over the integral closure of \(R\) in \(C\) into the group of generic
sections. A generic section with integral
character values lifts by restricting the codomain to the integral closure
before applying `MonoidHom.toHomUnits`. For a section with all chosen
branch values integral, the translated characters give integrality on
every branch. The integrality criterion of `pointedOrbitDescent` therefore
supplies the lift. Conversely evaluation preserves integrality.
