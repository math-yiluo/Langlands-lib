# First return on a doubled restricted root

This is the root calculation for the exceptional sign in the norm test of Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales orbitales*, §§3.3 and 3.8, used for the centralizers of *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3. Let $\theta$ preserve the base and let $d$ be the minimal period of a root $i$.

`double_iff` proves that $i$ restricts to twice another root on the invariant cocharacters if and only if
$$
i=a+\theta^d a
$$
for some root $a$. This is `Exchanged` for the $d$th power. The converse uses only invariance, so `double_of_exchanged` allows any power in that direction.

For the forward implication `positive_pair` gives a translate $a$ of a lift of the half-root such that $\langle i,a^\vee\rangle>0$. The difference $b=i-a$ is a root and agrees with $a$ on the invariant lattice. Thus the two are in one cycle by `sameCycle_iff`.

The off-diagonal Cartan entries in one cycle are nonpositive because a difference of two roots in that cycle cannot be a root. Positivity of the column sum gives the lower bound $-1$ and at most one neighbour with entry $-1$. When $a+b$ is a root the entries for $a,b$ cannot vanish, since reflection would give a difference root. Consequently every power carrying $a$ to $b$ carries $b$ to $a$ and fixes $i$.

`first_return` now rules out $\theta^d a=a$, since every power fixing $i$ would then fix $a$. The pairing of $i$ with $(\theta^d a)^\vee$ is one. Since the only positive entry in a column of this cycle is the diagonal, $\theta^d a$ must equal $b$. Finally $a$ evaluates to one on the sum of the coroots of the cycle. This precludes another doubling by parity, as proved in `not_double_of_sum`.
