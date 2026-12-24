# Transport of quadratic relative parameters

Take the change of lift $e:W_u\to W_v$ from `changeFlip` attached to
$N(x)=u/v$, so that $e(j_u)=xj_v$. The parity action on the dual torus
is unchanged. Thus pullback gives the equivalence `changeFlipCocycles`
between dual cocycles. The Weil section also depends only on parity, so
`relativeMatrix_changeFlip` identifies the ambient homomorphism of the
pullback with the pullback of the ambient homomorphism.

Assume characteristic zero, a nonsplit quadratic field, `LocalClasses d`
and non-norms $u,v$. Pullback preserves `relativePair`. The proof evaluates
both characters on the image of the surjective Hilbert map and uses the
fact that $e$ fixes the kernel pointwise.

For cocycles $a$ on $W_u$ and $c$ on $W_v$ with equal torus characters,
write $M_a,M_c$ for their ambient matrices, and $J$ for the dual torus
embedding `SL2.j`. The precise conjugation criterion is

$$
 (\forall w,\ M_c(e(w))=J(t) M_a(w) J(t)^{-1})
 \quad\Longleftrightarrow\quad c(e(j_u))=a(j_u)(t^2)^{-1}.
$$

`relativeMatrix_conj_iff` reduces conjugation to a coboundary. Evaluating
at $j_u$ gives necessity. For sufficiency, `relativeParameterAt_pair`
expresses each cocycle in terms of the common character and its value at
$j_u$. The coboundary is trivial in even parity and equals $(t^2)^{-1}$
in odd parity.

This gives the change of section for the normalized χ-embedding of
Langlands and Shelstad, *On the definition of transfer factors*, §§2.5–2.6
and 3.5 in elliptic SL₂ coordinates. The parameter on $W_u$ is trivial on
$j_u$, while the one on $W_v$ evaluated on $xj_v$ takes the value
$\chi(x)^{-2}$ at the generating cocharacter by `relativeParameter_chi`
and `chiValue_eq`. Thus `relativeChiMatrix_changeFlip` gives conjugation
by `torus (χ x)` on the entire relative Weil group.
