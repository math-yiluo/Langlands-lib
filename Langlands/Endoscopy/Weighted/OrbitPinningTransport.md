# Transport of the Lie splitting class

The base value in [LieSplitting](LieSplitting.md) is a Lie root product times the character evaluated at the inverse splitting class. `LieSplitting.PinningChange` gives conditions on two sets of splitting data over a pointed [orbit transport](OrbitTransport.md) $\tau$. Write $\tau$ also for the induced homomorphisms of groups and stabilizers. The pinning elements satisfy

$$g'=u\,\tau(g)b,$$

where $u$ is Galois fixed and $b$ belongs to the target stabilizer. The coroot factors are carried to one another, and the Springer representatives satisfy $n'_\sigma=b^{-1}\tau(n_\sigma)b$.

`raw` expands $r'_\sigma n'_\sigma (g')^{-1}\sigma(g')$. The factor $u$ cancels and $r'_\sigma$ commutes with $b$ since the stabilizer has abelian coordinates. The result is $b^{-1}\tau(c_\sigma)\sigma(b)$ for the source splitting cocycle $c$. In the abelian coordinates, `inverse` gives the coboundary formula for the inverse cocycle with cochain $e'(b)^{-1}$. Passing to the quotient gives `inverse_class`.

If the target character pulls back to the source character, `pairing` proves agreement on these classes. `base_eq` uses equality of the two Lie root products to identify the full base values. Then `factor_eq` transports the factors on every point obtained by a geometric transporter to a rational point of the stable orbit. These assertions are conditional on the displayed change of pinning and the compatibility of the root and character data.
