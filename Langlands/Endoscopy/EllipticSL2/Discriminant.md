# The moving determinant for regular elements of SL₂

`Langlands.Endoscopy.EllipticSL2.DiscriminantStatement` compares an
adjoint determinant on the group scheme with the factor in the elliptic
transfer formula. The determinant `signedDiscriminant p` uses the actual
[adjoint differential and moving quotient](../SimultaneousTransfer/AlgebraicOrbit.md)
for the identity twist. Thus for $A=d\operatorname{Int}(p)$ the endomorphism
is $1-A$ on the quotient of the Lie algebra by $\ker(1-A)$.

The first assertion is over **any** characteristic-zero field. Write
$p$ for the section with [matrix](Models.md) $\delta\in\mathrm{SL}_2(F)$.
If $\operatorname{tr}(\delta)^2\ne 4$, the signed determinant must equal
$4-\operatorname{tr}(\delta)^2$. To see the sign, let $c,c^{-1}$ be the
distinct geometric eigenvalues. The two moving root spaces have weights
$c^2,c^{-2}$, giving

$$
 (1-c^2)(1-c^{-2})=4-(c+c^{-1})^2.
$$

Over a nonarchimedean local field `deltaIV δ` is defined by taking the
nonnegative real square root of the residue-normalized absolute value of
$\operatorname{tr}(\delta)^2-4$ and including it in $\mathbb C$. The
second assertion takes $F$ of characteristic zero and $\delta$ in the
trace fibre of $M_d(a+b\eta)$ for $d$ nonsquare, $\eta^2=d$,
$a^2-db^2=1$ and $b\ne0$. It requires

$$
 \operatorname{tr}(\delta)^2-4=4db^2,\qquad
 \operatorname{sqrtDiscriminant}(p)=\Delta_{\mathrm{IV}}(\delta)
       =|2b|_F\sqrt{|d|_F}\ne0.
$$

The absolute value removes the sign of the signed determinant. The last
expression retains the factor $|2|_F$ also in residue characteristic two.
The comparison concerns the positive discriminant contribution only.
There is no choice of additive character or orbital measure here.

The source is T. Kaletha, *Lectures on the Stable Trace Formula with
Emphasis on SL₂*, §3.5, part (5) on printed p. 69 and Example 3.37 on
pp. 74–75 (`singapore-endoscopy-beyond-2024`, PDF pp. 82 and 87–88,
SHA-256 `4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The endoscopic torus has no roots. The trace description derives from the
two moving roots of the ambient group, with the extended absolute value
of $c-c^{-1}$ expressed by the square root in the ground field. The
module states the comparisons without proving them.
