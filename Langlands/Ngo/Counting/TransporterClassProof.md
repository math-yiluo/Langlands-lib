# Independence of the loop transporter and Frobenius comparison

`Langlands.Ngo.Counting.transporterClass` proves `TransporterClassStatement`, the comparison of weights for Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.5.1, 1.7 and 8.2.4–6. It uses the given Frobenius comparison on locally constant cocycles.

For two loop transporters $g,h$ with the same endpoint, $k=g^{-1}h$ stabilizes $y$. Thus
\[
 h^{-1}\sigma(h)=k^{-1}(g^{-1}\sigma(g))\sigma(k).
\]
Under $\varphi$ the extra factors become $\varphi(k)^{-1}$ and $s(\varphi(k))$. They cancel in the commutative coinvariants by `twistClass_apply`. This proves `same_endpoint`.

Write $z(\gamma)=b^{-1}\gamma(b)$. Local constancy of the orbit map of $b$ gives local constancy of this stabilizer cocycle and of $\iota z$. By `TrivialOnInertia`, choose $d$ in the stabilizer of $x$ with $z(i)=d\,i(d)^{-1}$ on inertia, using surjectivity and injectivity of $\iota$. Then $u=bd$ is inertia-fixed and has the same endpoint as $b$. The Frobenius lift sends $u$ to an inertia-fixed $v$ with $J(v)=\sigma(J(u))$. The equality
\[
 u^{-1}v=d^{-1}z(F)F(d)
\]
shows that the right hand side is inertia-fixed, as is its image under $\iota$. Apply `IsFrobeniusComparison` using $\iota(d)$ and this image. Compatibility on stabilizers identifies the resulting class with the image of $J(u)^{-1}\sigma(J(u))$. Finally, compatibility on endpoints lets `same_endpoint` replace $J(u)$ by $g$.
