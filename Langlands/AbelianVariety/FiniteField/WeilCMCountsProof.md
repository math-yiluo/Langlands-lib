# Computing the CM multiplicities

For the nonzero integer $x$ of $L$, write $m_w$ for the multiplicity of the
prime $w$ in the principal ideal $(x)$. Thus $v_w(x)=\exp(-m_w)$ in the
multiplicative value group. For $w$ over $p$, the ramification index is the
multiplicity in $(p)$, so $v_w(p)=\exp(-e_w)$.

Conjugation identifies membership of $x$ in every power of $\bar w$ with
membership of $\bar x$ in the corresponding power of $w$. Comparing the
valuation bounds associated with those powers gives
$v_{\bar w}(x)=v_w(\bar x)$. Thus applying $v_w$ to $x\bar x=p^a$ yields
$m_w+m_{\bar w}=ae_w$. Conjugate primes have equal residue degrees by
invariance under the automorphism of the ring of integers. Set
$n_w=m_w(f_w/a)$ using natural number division. For $w$ over $p$ the
division is exact, giving $n_w+n_{\bar w}=e_w f_w$.

To compare $v_w(x)^b$ and $v_w(y)^a$, raise both sides to the positive power
$e_w f_w$. The local formula for $y$ reduces the equality to
$b e_w f_w m_w=a b e_w n_w$, which follows from the same exact division.
