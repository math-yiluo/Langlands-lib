# Real roots fixed at a Cartan element

For the real walls in the chamber argument of Knapp, *Representation
Theory of Semisimple Groups* (1986), proof of Theorem 12.6, printed
pp. 434–436, we need to restrict the set of real roots according to a
Cartan element. `IsFixedRealRoot k α` means that $α$ is real and its
root character takes the value one at $k$. The lemmas here derive
properties of these roots from the adjoint action.

For a θ-stable Cartan, the set is closed under negation by duality of
root characters. For two distinct such roots $α,β$ with $β(H_α)>0$,
`IsFixedRealRoot.sub_of_pos` puts $β-α$ in the same set. Indeed, take
normalized root triples with positive vectors $E$ and $Y$ respectively.
If $[E^†,Y]=0$, Jacobi gives
$[H_α,Y]=-[E^†,[E,Y]]$. Pairing with $Y^†$ by the invariant trace form
would equate $β(H_α)$ times the positive squared norm of $Y$ to the
negative squared norm of $[E,Y]$. Thus $[E^†,Y]$ is nonzero. Its
complexification exhibits the difference root and is fixed by the
adjoint action of $k$, which proves the character equality.

Finally, under the connected real points hypothesis and with the zero
group equal to the full group, regularity of $k\exp X$ implies that every
fixed real root has nonzero real value on $X$. Otherwise its root
character at the regular element would equal one by exponentiation.
