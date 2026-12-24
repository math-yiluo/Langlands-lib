# Dual root groups of the elliptic SL₂ comparison

This gives the root group calculations for the dual splitting of Langlands and
Shelstad, *On the definition of transfer factors*, §2.6, in the adjoint model
`Data.SL2EllipticTorus`. In the basis $(e,h,2f)$ the torus has diagonal
$(z,1,z^{-1})$. Evaluation at the generating cocharacter identifies `SL2.j`
with this torus. To compute its centralizer in the dual group, first commute
with the element at $-1$. The description `centralizer_sElt` gives the torus
and its Weyl coset. The latter inverts the torus and hence cannot centralize
the element at $2$.

The maps `dualRoot a true` and `dualRoot a false` are the upper and lower
adjoint root maps evaluated at $ac$ in the respective matrix coordinates.
Matrix multiplication gives the additive law and weights $1$ and $-1$.
The entries at positions $(0,1)$ and $(1,0)$ give injectivity for $a\ne 0$.

`dualRoot_weight` proves that these exhaust the possible nonzero weights of
nontrivial abstract root homomorphisms. Suppose $|n|>1$. A primitive
$|n|$-th root of unity $z$ acts trivially on a weight-$n$ image. The diagonal
entries of its matrix separate the middle coordinate from both outer ones,
so every matrix in this image commutes with the element at $-1$. Its square
lies in the torus by the same description of the centralizer. Applying this
to the image of $c/2$ puts the image of $c$ in the torus. Finally
`eq_one_of_toral` takes a torus parameter whose $n$-th power is $2$.
The weight law and commutativity give $u(2c)=u(c)$, and additivity gives
$u(c)=1$. This last argument works for every nonzero $n$.
