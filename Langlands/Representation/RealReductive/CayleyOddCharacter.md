# A common odd character forces even pairings

For a theta-stable Cartan $\mathfrak h$, fix a set $U$ of Cartan vectors
and a group character $\chi$ of the compact part of its Cartan subgroup
in the zero group. `IsOddOn` requires every root vanishing on $U$ to be real
and $\chi(m_\alpha)=-1$ for every normalized triple of every such root.
Here $m_\alpha$ is the square of its reflection representative.
`IsOddOn.even` gives `HasEvenRealPairingsOn U`, the hypothesis used for
strong orthogonality in `CayleyEvenRoots`.

The proof adapts the half-period calculation of `VoganCorootSigns` and the
reflection argument of `VoganSingularRoots` to this Cartan. The square
centralizes the Cartan by involutivity of the reflection, giving
`cartanCorootSign`. On the Cartan algebra the exponential of $\pi i X$ is
multiplicative under addition since the Lie brackets vanish. The formula
`corootSign_eq_complexExp` from `CayleyLeviCenter` therefore takes integral
relations among coroots to multiplicative relations among their signs.

Suppose $\alpha$ and $\beta$ both vanish on $U$ and $\beta$ belongs to the
negative coroot roots of the triple for $\alpha$. Integrality of the
$\mathfrak{sl}_2$ weight shows that $k=\beta(H_\alpha)$ is an odd integer.
Transport the first triple by the second reflection representative. Its
coroot is $H_\alpha-kH_\beta$, so its sign is $m_\alpha m_\beta$ since
$m_\beta^2=1$. The reflected root still vanishes on $U$, which the
reflection fixes pointwise. Its character value must then be both $-1$
and $(-1)(-1)=1$, a contradiction. The argument assumes the common
character and makes no assertion of its existence.
