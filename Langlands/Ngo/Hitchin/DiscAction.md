# Translation on modifications and the diagonal relation

This is a categorical calculation for the diagonal action in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.15, pp. 84–85.
It uses the framed action of `FramedTwist` and the equivalence of local
presentations with open frames in `DiscDiagonal`.

Let $j$ restrict translating objects to the open, obtained from a patching
equivalence $e$. Let $r$ restrict pairs. The categories on the open are
groupoids for the quotient calculation. Let $d$ be an equivalence from a
category $C$ of modifications to pairs framed by $P$ on the open. Write
$Q_M$ for the underlying global pair of $d(M)$ and $i_M$ for its frame.
The input `FramedAction` gives a functor $t$ on global objects with a
natural bijection from frames of a translating object $R$ to frames of
$t(R,Q_M)$ for each $i_M$.

`lift` acts on framed objects using that bijection. `act` transports this
functor along `framedGlue` and $d$ to give a bifunctor on modifications.
The adjunction of $d^{-1}$ with $d$ identifies local arrows out of a
translate with maps of framed global pairs via `decode`.

For fixed $R,M,N$, a `Representative` comprises

* a tuple $L$ of translating modifications and an isomorphism
  $b:G(L)\simeq R$ from its gluing,
* a local arrow $h:\operatorname{act}(L,M)\to N$.

`Related` asks for a map $f:L\to L'$ satisfying $b'G(f)=b$ and
$h'\operatorname{act}(f,1)=h$. The map `realize` decodes $h$, forgets the
frame and precomposes with $t(b^{-1},1)$. The result is an arrow
$g:t(R,Q_M)\to Q_N$.

`related_iff` shows that the fibres of `realize` are exactly this relation.
In one direction use naturality of `decode`. In the other, `frame_spec`
requires the translated frame followed by $r(g)$ to equal $i_N$. Cancelling
$r(g)$ and using the frame bijection recovers the frame of $R$. Equality of
those frames gives a compatible map $f$ by `Presentation.related_iff`.
Naturality and injectivity of `decode` give the remaining equation on $h$.
For surjectivity, use $r(g)^{-1} i_N$ to choose a frame of $R$, present it
locally, then decode in reverse. `Representative.quotientEquiv` follows.

The calculation concerns arrows with fixed ends and fixed global difference.
It supplies neither a stackification nor geometric properties of a reduced
quotient.
