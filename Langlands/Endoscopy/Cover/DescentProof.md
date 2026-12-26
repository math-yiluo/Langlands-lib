# Descent of anti-genuine functions and genuine characters

`Langlands.Endoscopy.Cover.descent` proves `DescentStatement`, the
algebraic descent used in Kaletha, *Covers of reductive groups and
functoriality*, Remark 4.5.2, p. 65, and §4.7, pp. 69–70. The auxiliary
kernel character is $\lambda_1$ in the Kottwitz–Shelstad convention.

Let $E$ and $D$ be the two extensions of $B$, with kernels $A$ and $Z$.
The proof treats functions and characters together initially. Choose
a homomorphism $t:\mathbb C^\times\to M$ to a commutative monoid. Given
$$
  f(ae)=t(\chi(a)^{-1})f(e),
$$
form $F(e,d)=f(e)t(\mu(e,d))$ on the fibre product. Multiplication by
$(a,1)$ leaves $F$ unchanged since $\mu(a,1)=\chi(a)$. The projection
to $D$ is `pullbackExtension` with kernel $A$. Choose a lift of each
element of $D$. Any other lift differs on the left by an element of this
kernel, so the value of $F$ defines a function $g$ on $D$. Now
multiplication by $(1,z)$ gives $g(zd)=t(\lambda_1(z)^{-1})g(d)$.

For `IsComparingCharacter.linear`, take $t$ to be inclusion into the
multiplicative monoid of $\mathbb C$. The formula on pairs is linear in
$f$. For `IsComparingCharacter.characters`, take $t$ to be inversion on
$\mathbb C^\times$ and take $f$ to be a character. The product on the
fibre product is multiplicative. Surjectivity lets us check the character
law for $g$ using products of lifts. Its restriction to $Z$ is
$\lambda_1$.

In both cases the reverse construction swaps $E$ and $D$ and uses the
inverse of $\mu$. Its kernel restrictions have the required signs.
Evaluating the two composites on compatible pairs cancels the two
multipliers. Finally, vanishing off any prescribed base locus is preserved
since both projections are surjective and $\mu$ has nonzero values.
