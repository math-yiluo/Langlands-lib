# Completing a connected component average

Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 418–419, (7.4.7)–(7.4.8), uses the connected component sum and a separate orbit coefficient. `OrdinaryProducts` in `DiscreteProducts` uses full component quotients. The finite calculation here compares the two normalizations for a given function on the full quotient. It makes explicit the additional value required in the even orthogonal case.

Write $A$ for `s.family.Full`, $H$ for `Late.components s k` and $d$ for `Late.orbitCount s k`. For $F:A\to\mathbb C$ the translated value `cosetValue` is

$$
V(t)=\frac{d}{|H|}\sum_{z\in H}F(t+z).
$$

Translation by an element of $H$ preserves this value. Summing over all $t$ and reversing the sums gives $d\sum_t F(t)$. If every $t$ or its translate by $a$ belongs to $H$, then $V(t)+V(a+t)=V(0)+V(a)$ since $a+a=0$. Summing this equality proves `full_average_iff`. It includes the case $H=A$ and $a=0$.

Suppose the degree of the global sum is the standard degree of `G`. For odd special orthogonal and unitary groups $H=A$ by definition. For symplectic groups the total degree is odd, so adding the central vector can make any representative have determinant zero. For even orthogonal groups with only even block degrees, every representative already has determinant zero. These cases give `components_full`. For an even orthogonal group with an odd block $i$, its coordinate generator $a$ changes the determinant, giving `odd_cover`. Since the total degree is even, the determinant descends to $A$, and `odd_outside` shows that this generator lies outside $H$.

Given the connected value $V(0)$, `completes_iff` characterizes the desired identity $d\sum_t F(t)=|A|W$. In the one-coset cases it requires $V(0)=W$. In the two-coset case it requires $V(0)+V(a)=2W$ for one odd block generator. This result does not supply a spectral interpretation of the second coset or extend the space of allowed tests.
