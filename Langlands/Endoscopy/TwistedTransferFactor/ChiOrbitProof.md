# Proof of the signed orbit formula

`chiOrbit` proves [ChiOrbitStatement](ChiOrbit.md). `oppArgument` substitutes the inverse norm and negative a-datum in the four branches of `rootArgument`. Clearing denominators gives $p=z^e m$, so nonvanishing of $p$ implies nonvanishing of $m$. `mapRootArgument` transports the formula by a field automorphism. In particular $p$ is fixed by the stabilizer of $\alpha$, and the relation with $z$ puts $m$ in the same field. Every automorphism reversing $\alpha$ takes $p$ to $m$.

`existsOrbitLift` uses $t=z$ on asymmetric orbits. For a symmetric orbit it chooses $1+z$ when this is nonzero. Indeed, $z(1+z^{-1})=1+z$. At $z=-1$ it takes $a_\alpha$ because the reversing automorphisms negate $a_\alpha$.

`chiPow` derives compatibility with natural powers using multiplicativity restricted to the root field units. In `signedChange`, two distinct opposite orbits contribute $\chi_\alpha(p)/\chi_\alpha(m)=\chi_\alpha(t^e)$ for each system. On a symmetric orbit put $u=p/t^e$. An automorphism $\sigma$ reversing the root fixes $u$ because $\sigma(p)=m$ and $t=z\sigma(t)$. Thus $u$ is fixed by the full stabilizer of the unordered pair. The two quadratic restrictions agree on $u$. Cancelling their values in the quotient leaves precisely the character quotient at $t$ raised to $e$.
