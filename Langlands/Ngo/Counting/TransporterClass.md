# Matching the two transporter classes

`Langlands.Ngo.Counting.TransporterClassStatement` spells out the compatibility needed when passing from Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.5.1 and 1.7, pp. 14 and 16, to §§8.2.4–6, pp. 143–145. It compares the classes before evaluating a character.

Use a left action of $B$ on $X$ compatible with $\Gamma$, a fixed point $x$ of $\Gamma$, and an equivariant identification $\iota:B_x\simeq A$ with a commutative group. Assume the orbit maps of $\Gamma$ on $B$ are locally constant, and `TrivialOnInertia I A`. For the loop description take an action of $G$ on $Y$, an automorphism $\sigma$ of $G$, and $f:X^\Gamma\to Y$ with $y=f(x)$. The homomorphism $J:B^I\to G$ carries the action of $F$ to $\sigma$ and sends transporters of $x$ to rational endpoints to transporters of $y$ to the corresponding endpoints.

The two ways from inertia-fixed stabilizer elements to $P$ agree. More precisely, $J$ followed by $\varphi:G_y\to P$ agrees there with $\iota$ followed by $j:A^I\to T$ and $\psi:T\to P$. The stabilizer and $\varphi$ respect $\sigma$ and $s$. Assume $e$ satisfies `IsFrobeniusComparison` for $I,F,j,s,\psi$.

For a transporter $b$ with $b\cdot x$ rational, take any $g$ with $g\cdot y=f(b\cdot x)$ and $c=g^{-1}\sigma(g)\in G_y$. Then
\[
 e\bigl(\iota_*\operatorname{inv}(b)\bigr)=[\varphi(c)]\quad\text{in }P/(1-s)P,
\]
where the left side uses the inclusion of torsion. Indeed, correcting $b$ on the right by a stabilizer element gives an inertia-fixed transporter $u$. Frobenius evaluation uses $u^{-1}F(u)$, whose image is $J(u)^{-1}\sigma(J(u))$. Since $J(u)$ and $g$ differ on the right by a stabilizer element, their images in the coinvariants coincide. This is the class identity behind the weight hypothesis in `LocalMassStatement`.
