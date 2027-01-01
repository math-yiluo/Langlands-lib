# Character powers and Cartesian lifts

`CharacterPowerStatement` supplies a criterion for lifting a torus map to a group cover while preserving genuine characters. It is a derived form of the character calculation for the torus restriction in Kaletha, arXiv:2209.14357v2, §2.2 and Construction 2.7.3, as used in §4.3 on p. 63.

Let the degree be $n>0$. Given a parameter $a$ for the finite torus cover, the corresponding genuine character $\chi$ exists uniquely. For any ordinary cocycle $z$ with $z(w)=a(w)^n$, the power $\chi^n$ is the pullback of the ordinary torus character $L(z)$.

Let $d:S\to G$ be a continuous homomorphism and $\psi$ a genuine character of a topological extension of $G$ by $\mu_n$. For each $s\in S$, require $\psi(y)^n=L(z)(s)$ at every lift of $d(s)$. This is equivalent to existence of a unique continuous homomorphism between the covers that exhibits the torus cover as a pullback over $d$ and takes $\psi$ back to $\chi$. The criterion concerns the chosen characters. It allows different base groups and makes no assumption that the target cover comes from a central cocycle of order dividing $n$.
