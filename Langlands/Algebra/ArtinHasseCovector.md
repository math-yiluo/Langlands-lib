# Fixed covectors and principal units

Fix a prime $p$, a perfect field $k$ of characteristic $p$, and a commutative $k$-algebra $R$ of characteristic $p$. For a coefficient map $a:\mathbb Z_p\to R$, Artin–Hasse evaluation of the initial coefficient identifies the Verschiebung-fixed full Witt covectors with the units $u$ such that $u-1$ is nilpotent. `unitCovector a u hu` is the constant covector with entries `inverseValue a u hu`. The construction commutes with algebra maps when the coefficient map is composed accordingly.

Indeed, the shift description of Verschiebung makes fixed covectors constant, and the nilpotent tail bound makes that constant nilpotent. Conversely a nilpotent element generates a nilpotent ideal, so its constant sequence defines a full covector. The inverse identities follow from `value_inverseValue` and `value_inj`, with `fixed_ext` giving uniqueness among fixed covectors.

For fixed covectors $x,y$, a window ending at zero is the initial segment of the corresponding constant Witt vector. By `WittVector.init_add`, the last coefficient of the window sum equals the corresponding coordinate in the sum of those Witt vectors. `Full.eventually_addWindow` therefore gives stabilization to the initial coefficient of the covector sum. Applying `value_repeated_add` proves `value_fixed_add`, and uniqueness gives `unitCovector_mul`.
