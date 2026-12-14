# Transferring the local norm test to the imaginary quadratic field

Let $K/E$ be the CM centre and $L\subset K$ the auxiliary imaginary quadratic
field. For any field $R$ over the rationals, `VirtualChange.evenAt_of_gram`
proves the local norm test `EvenAt L R 1` for a rational change $b$ if
$1\otimes b=g^*g$ for a unit in $R\otimes_{\mathbf Q} A$. Here the algebra
is division over its centre and the rational similitude is regular.

The reduced norm on $K[\gamma]$ is its field norm because regularity makes
the minimal polynomial have the reduced degree. For a symmetric element
this norm comes from some $e\in E$. By multiplicativity and compatibility
with the involution, taking reduced norms in the displayed equation and
rewriting the centre in rational scalar coordinates gives
$e\otimes 1=x\bar x$ in $K\otimes_{\mathbf Q} R$ (`exists_norm_of_gram`).

`centerProduct` identifies $E\otimes_{\mathbf Q} L$ with $K$. Its image is an
$E$-subalgebra containing an element moved by conjugation and so is all of
the quadratic extension. The dimensions agree. Regroup the tensor factors
as $E\otimes_{\mathbf Q}(L\otimes_{\mathbf Q} R)$. Conjugation acts only on
$L$. Taking the determinant norm in the $E$ factor carries the equation to
$N_{E/\mathbf Q}(e)=w\bar w$ by naturality. The quadratic tensor norm formula
identifies the right hand side with a norm to $R$ even in the split case.
This proves `exists_norm_of_center` and hence the claimed test. The argument
is a restriction of scalars calculation using the Library's Harris reduced
norm identities and quadratic tensor norm identity.
