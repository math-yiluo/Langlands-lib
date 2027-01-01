# Comparing standard integral domains under refinement

`stageRadicalQuotient` proves `StageRadicalQuotientStatement`. Write $i$ for
the common embedding of the intermediate Levi in the ambient group. For
the two outer charts $L,L'$ and their refinements $P,P'$ by $Q$, the key
identity is
$$
U_P\cap U_{L'}=U_L\cap U_{L'}.
$$
Indeed, write an element of the left side as $a\,i(b)$ with $a\in U_L$ and
$b\in U_Q$. Realize $L$ by a cocharacter whose centralizer is $i(M)$.
Conjugation by powers of its value at a contracting field element sends
$a$ to $1$ in the limit and fixes $i(b)$. These conjugations preserve
$U_{L'}$, which is closed, so $i(b)\in U_{L'}$. Injectivity of the ordinary
product chart for $L'$ gives $b=1$. The reverse inclusion is immediate
from `RadicalProduct`.

Thus inclusion $U_{L'}\to U_{P'}$ induces an injection on the stated
quotients. The product homeomorphism of `compositeRadical` for $P'$ writes
every representative as $i(v)u$ with $v\in U_Q$ and $u\in U_{L'}$. Since
$i(v)\in U_P$, the representative $u$ has the same class. This gives
surjectivity. Projection onto $u$ is continuous, so the quotient topology
gives continuity of the inverse as well as of the forward map.

Finally the homeomorphism intertwines right translations by $U_{L'}$ with
translations by their images. Transporting the second measure back gives
a nonzero regular right invariant measure on the first quotient. The theorem
`exists_pos_smul_eq_of_rightInvariant_quotient` compares this measure with
the first one. Pushing the equality forward gives the claimed positive
factor. Only the common Levi of the outer charts, the two radical product
formulas and the target composite identification are needed for this proof.
