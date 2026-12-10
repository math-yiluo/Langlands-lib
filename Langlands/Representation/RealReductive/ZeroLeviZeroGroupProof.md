# Proof that the zero Levi is its own zero group

`zeroLeviZeroGroup` proves `ZeroLeviZeroGroupStatement` by showing that every
element `m` of the zero Levi belongs to its zero group. View `m` as a Levi
element `l`. The component identity
`ParabolicPair.zeroLeviPart_mul_splitPartExp_of_mem` at split exponent zero
shows that `ParabolicPair.zeroLeviPart` sends `l` to `m`.

Given a continuous real character `χ` on the zero Levi, compose `χ` with this
continuous projection. The resulting character of the Levi has square one
at `l` by the defining property of the zero Levi. Its value at `l` is
`χ m`, so `RealReductiveGroup.mem_zeroGroup` gives the required inclusion.
This implements the argument from the definition and Levi product in
Wallach, *Real Reductive Groups I* (1988), §2.2.2 and §§2.2.6–2.2.7.
