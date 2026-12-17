# Lifting torsion and factoring a character

`Langlands.GroupTheory.twistQuotient` proves
[`TwistQuotientStatement`](TwistQuotient.md). This is the character descent
argument using (8.2.9) in Ngô, *Le lemme fondamental pour les algèbres de
Lie* (2010), proof of Proposition 8.2.7, printed pp. 147–149.

Let $\pi:P\to Q$ be a surjection of commutative groups with finite kernel
$N$, intertwining $s$ and $t$. Since $\pi$ carries $d\,s(d)^{-1}$ to
$\pi(d)\,t(\pi(d))^{-1}$, `QuotientGroup.map` induces the homomorphism
$r:P_s\to Q_t$ of coinvariants.

If $r([p])=1$, write $\pi(p)=q\,t(q)^{-1}$ and lift $q$ to $d$. Then
$p\,(d\,s(d)^{-1})^{-1}$ belongs to $N$ and still represents $[p]$.
Conversely, every element of $N$ maps to the identity in $Q_t$. Thus
$\ker r$ is the image of $N$ in $P_s$.

Restrict $r$ to the torsion subgroups to obtain $\rho$. For a torsion
class in $Q_t$, lift a representative along $\pi$ and take its class $a$
in $P_s$. Some positive power $a^n$ lies in $\ker r$, so it is the image
of an element of the finite group $N$ and has finite order. The lemma
`IsOfFinOrder.of_pow` now gives finite order of $a$ itself. This proves
surjectivity of $\rho$.

Every pullback character is trivial on the classes of elements of $N$.
Conversely, triviality there gives $\ker\rho\subseteq\ker\kappa$ by the
kernel computation. Choosing a right inverse of $\rho$ as a map of sets,
`MonoidHom.liftOfRightInverse_comp` supplies a homomorphism $\chi$ with
$\chi\circ\rho=\kappa$. This works for any commutative group of values.
