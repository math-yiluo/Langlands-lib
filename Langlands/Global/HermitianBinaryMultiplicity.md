# Many reduced pairs at a dyadic scale

`HasBinaryMultiplicity` uses the same transformations, measure and pairing hypotheses as `HasBinaryReduction`. The real scale is now $r=2^n$ for a natural number $n$. There is one first column and an injective family of $2^n$ second columns. Each pair has the prescribed Gram triple. All finite images and all real images after scaling the two columns by $r$ and $1/r$ respectively lie in uniform compact sets. A positive $n$ requires a hyperbolic reference.

`HasBinaryReduction.many` derives this property from `HasBinaryReduction` for a Hermitian pairing and a nonzero rational skew element $z$. Round the scale $s$ down to $r$ using `exists_nat_pow_near`. The two extra real factors lie in $[0,2]$. If $n=0$, keep the one pair. Otherwise the reduced columns $x,y$ are hyperbolic. The columns $y+x(iz)$ for $0\le i<r$ have the same Gram data with $x$ since $iz$ is skew. Pairing with $y$ gives $iz$, so they are distinct.

At the finite places the coefficients $i$ lie in the compact subring of integral finite adeles. At the real place the extra term after reciprocal scaling is the scaled first column times $(i/r^2)z$. The coefficient lies in $[0,2]$, so continuity again gives a uniform compact bound.
