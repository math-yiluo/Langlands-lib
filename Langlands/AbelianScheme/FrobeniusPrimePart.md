# The prime part of a Frobenius ideal

The two lemmas here give the arithmetic step in the finite-field Lie rank formula. They follow from ideal factorization, finiteness of the class group and the normalization of the height-one valuation in Mathlib.

Suppose a nonzero integer $\pi$ of a number field divides a power of $p$. Let $w$ lie above $p$, and let $x$ be idempotent modulo $p$ with residue one precisely at $w$ among the primes above $p$. Write $m$ for the multiplicity of $w$ in $(\pi)$. In `split_prime_part` take $h$ to be the class number. Then $w^{hm}$ is principal, say $(a)$, and divides $(\pi^h)$. Write $\pi^h=ab$. The multiplicity of $w$ in $(\pi^h)$ is exactly $hm$, so $b$ is outside $w$. Now $a$ divides $(1-x)^{hm}$. Every prime containing $b$ lies above $p$ and differs from $w$, so it contains $x$ by idempotence. Thus $x$ belongs to the radical of $(b)$, giving $b\mid x^j$ for some $j$.

In `valuation_of_prime_part`, let $p$ be prime, $q=p^r$ and suppose $N((a))=(q^h)^d$. Since $N(w)=p^{f_w}$, cancelling $h$ gives $f_w m=rd$. The multiplicity of $w$ in $(p)$ is its ramification index $e_w$. Multiplying the equality by $e_w$ and passing to the multiplicative valuation yields $v_w(\pi)^{e_w f_w}=v_w(q)^d$.
