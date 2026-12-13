# Conjugation of a split triple to its Cartan lines

For a real $\mathfrak{sl}_2$ triple $(H,E,F)$ in the Lie algebra of a real
reductive group, put $q=uv+y^2$ and $t=\sqrt{|q|}$. The function
`rankOneNormalVector` returns $tH$ for $q>0$ and $t(E-F)$ otherwise.
Assume $u>0$ and $q\ne0$, let $b$ fix the triple under the adjoint action,
and let $Z$ commute with the triple in the Lie algebra.
`exists_adjoint_rankOneNormalVector` constructs an element $g$ commuting
with $b$, fixing $Z$ under the adjoint action, and carrying the normal vector
to $uE+vF+yH$. Thus `isConj_exp_rankOneNormalVector` shows that adding $Z$,
exponentiating, and multiplying on the left by $b$ gives conjugate group
elements. The choice of compact ray uses the sign of $u$.

The proof is an explicit consequence of the triple relations. On a vector
annihilated by $(\operatorname{ad} X)^3$ the adjoint exponential series
truncates after the quadratic term. For positive $q$ conjugate $tH$ by
$\exp(-u E/(2t))$, giving $uE+tH$. For negative $q$ conjugate $t(E-F)$ by
$\exp(\tfrac12\log(u/t)H)$, using `adjoint_exp_smul_of_lie_eq_smul` to
obtain $uE-(t^2/u)F$. Each result has the form $uE+wF+aH$ with
$uw+a^2=q$. The final conjugation by $\exp(sF)$ gives coefficients
$(u,w+2sa-s^2u,a-su)$ by the truncated formula. Take $s=(a-y)/u$ and use
the invariant to identify the second coefficient with $v$. Each exponential
commutes with $b$ by `exp_adjoint_eq` and fixes $Z$ by the eigenvector formula
at eigenvalue zero.
