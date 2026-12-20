# Integrating a spin coefficient above a general real block

Write $B(a,v,T)$ for the matrix with top row $(a,v)$, lower block $T$ and
zero lower left column. `IsSpinRow t S s` says that $s$ continuously lifts
the orthogonal polar factor of $B(t,w,S)$ to the spin group. It leaves the
value at $w=0$ unspecified. Write $U(w)$ for the Clifford unit of $s(w)$.

`integral_spinRow_weighted` takes $a>0$ and lower blocks $T,S$ with singular
frames for $d,d^2$ respectively, where $d$ has positive distinct entries.
Suppose `IsSpinRow` holds for $t=a^2$, $F,J$ are measurable, $J$ is integrable,
and $p$ is a real-linear functional on the Clifford algebra with complex values.
Put $W(x)=$ `triangularWeight 2 x`. Assume

$$p(U(w))F(v)=\sqrt{W(u^2)}\,J(w)$$

whenever $B(a,v,T)$ and $B(a^2,w,S)$ have singular frames for $u,u^2$ with
$u^2$ strictly increasing. Then

$$p(U(0))\int F(v)\,dv=\sqrt{W(d^2)}\int J(w)\,dw.$$

The proof rotates the two rows independently by the respective right singular
frames, preserving Lebesgue measure. For $S=L\operatorname{diag}(d^2)R^t$,
we may take $\det R=1$ by multiplying a common column of $L$ and $R$ by
the original determinant of $R$. In dimension zero the determinant is already
one. Let $r$ lift $\operatorname{diag}(1,R)$ and let $\sigma$ be the normalized
spin lift for the diagonal lower block $\operatorname{diag}(d^2)$.
`IsSpinRow.frame_eq` gives

$$s(Rw)=s(0)r\sigma(w)r^{-1}.$$

Indeed, the projections agree by the block multiplication formula and
orthogonal equivariance of the polar factor. The two continuous lifts agree
at zero, hence everywhere. Absorbing the fixed Clifford units on the left
and right into $p$ reduces the claim to `integral_spinColumn_weighted`, since
the two block rotations also transport the singular frames in the hypothesis.
