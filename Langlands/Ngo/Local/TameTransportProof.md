# Proof of transport in tame coordinates

`tameTransport` proves `TameTransportStatement` from the module
`Langlands.Ngo.Local.TameTransport`. As in `tameRepresents`, write $n$ for
the common degree of $L/K((t))$ and $L'/K'((t'))$. Write
$N=\sum_{i=0}^{n-1}s^i$ (`cyclicSum`) and
$W=-\sum_{i=0}^{n-1}i s^i$ (`cyclicWeight`), with $N'$ and $W'$ the same
operators for $s'$. The proof has a lattice part (`cyclic_transport`) and a
field part (`tameResidue_transport`, `tameLeading_transport_of_integral`
and `tameOrder_transport`), which the final theorem combines.

`cyclic_transport` uses the permutation $i\mapsto ai\bmod n$ of the
integers from $0$ through $n-1$. Cancellation modulo $n$ gives injectivity,
and finiteness gives surjectivity. The intertwining condition $bs'=s^ab$
and $s^n=1$ give $b(s')^i=s^{ai\bmod n}b$. Reindexing gives $bN'=Nb$.
For the weight, `weight_product` writes $\zeta^{y(Wx)}$ as the inverse
of the product of $(\zeta^i)^{y(s^i x)}$. The same permutation works on
this product because $\zeta^n=1$. This gives
$(\zeta^a)^{y(bW'x)}=\zeta^{y(Wbx)}$.

`TameBaseCompatible.integralMap` restricts the field map to integral
closures by transporting monic equations. In the two chosen coordinates,
compose this restriction with reduction in the target. On a base series
expanded by $t\mapsto u^n$ the result is $f$ of its constant coefficient.
In particular the parameter $u$ maps to zero since its $n$th power does,
and constants map by $f$. Splitting off the constant term of an arbitrary
series proves compatibility with reduction (`tameResidue_transport`). On
integral units, `tame_integral_spec` identifies the residue with the
leading coefficient. Units of order zero are exactly the integral units
(`tameOrder_one_iff`), so the leading coefficient of a unit of order zero
transforms by $f$ (`tameLeading_transport_of_integral`).

In `tameOrder_transport`, the image of the source parameter and the target
parameter have the same $n$th power, the image of $t$, because the two
degrees are equal. Cancelling $n$ in the integer order group shows that
the image of the source parameter has order one. Factor a general element
into a power of the parameter and an integral unit (`tame_factor`) to
obtain preservation of order.

Finally `tameTransport` uses $bN'=Nb$ and preservation of order to
transport the order test. If $N'x=0$, then $N(bx)=b(N'x)=0$. The source
order test now shows that the value of $p$ at $bx$ has order zero. This
allows the leading-coefficient comparison. The weight identity then finishes the proof.
