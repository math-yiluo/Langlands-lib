# Transport of the torus measure to the rational stabilizer

`Langlands.Ngo.Counting.rationalOrbitalModel` proves `RationalOrbitalModelStatement`. This is the single-class step of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 8.2.5, pp. 145–146.

Put $j(h)=b i(h)b^{-1}$. To compute the stabilizer $J$, suppose $j(h)=t(a)$. Applying Frobenius to $t(a)b=b i(h)$ gives $t(\sigma a)\rho(b)=\rho(b)i(h)$. Since the torus is commutative, $t(\sigma a)$ commutes with $t(z)$. Multiplying on the left by $t(z)$ and using $t(z)\rho(b)=b$ gives $t(\sigma a)b=b i(h)$. Cancellation and injectivity give $\sigma a=a$. This is `fixed_torus_element`.

Thus $a=f(x)$ for some $x$. Since $j d=t f$ and $j$ is injective, $h=d(x)$. Conversely $j d=t f$ puts every $d(x)$ in $J$. The map $j$ is an embedding by left and right translation. The stabilizer is closed as the preimage of the closed image of $t$. The composite $j d$ is an embedding, so $d$ is one too. In `stabilizer_equiv` we restrict its codomain to $J$, use bijectivity for a group isomorphism $E$ and deduce continuity of its inverse by composing with the embedding.

For $\varphi=\pi E^{-1}$ the image is $P^s$. Commutativity makes this exactly the set of $h$ with $hp\,s(h)^{-1}=p$. The equality of loci transports the given fixed-twist bijection without changing the underlying cosets. Checking arrows on elements $E(a)$ proves the required equivalence for every element of $J$. Now `unitTransversal` uses the finite skeleton and preservation of $U$ to produce a finite transversal.

The preimage of $\ker\varphi$ under $E$ is $M$. Hence $\ker\varphi=E(M)$ is compact and open and has volume $dt(M)$ for the transported Haar measure. Together with the assumed quotient integration formula these facts give `IsOrbitalModel`.
