# The form on the descended dual space

`fixedF` restricts dual Frobenius to the period space when Frobenius and
$\pi$ commute. The restriction is semilinear for a compatible automorphism
of the period field and its $r$-th power cancels pullback by $\pi$.

Write $H$ for a linear map from the dual space to the original space.
Assume that $F(Hf)=pH(F^*f)$ and $\pi H(f\circ\pi)=p^r u Hf$. For
$B(x,y)=x(Hy)$, the first identity gives
$\sigma^r B(x,y)=p^r B((F^*)^r x,(F^*)^r y)$. The second identity and
the period condition therefore give $u\sigma^r B(x,y)=B(x,y)$ on the
period space. This is `fixedDual_pairing`.

Given a nonzero $d$ with $u\sigma^r d=d$, division by $d$ makes the
values periodic. When $J$ is the fixed field, `nonempty_fixedForm` uses
`VirtualWitt.exists_descended` to obtain the bilinear form over $J$.
`FixedForm.alt` transfers alternation, while `FixedForm.perfect` uses
finite dimensionality, spanning after scalar extension, and surjectivity
of $H$. If $\sigma u=u$, then $d/\sigma d$ also comes from $J$. For its
preimage $c$, `FixedForm.step` proves that multiplication by $pc$ takes
the value on two Frobenius images to the Frobenius of the original value.
