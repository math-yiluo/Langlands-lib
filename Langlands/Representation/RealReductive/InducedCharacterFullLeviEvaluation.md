# Evaluation of normalized induction for the full Levi

When \(MA=G\), the zero Levi is \(M={}^{0}G\), which contains \(K\).
For a unitary Hilbert representation \(\delta\) of \(M\), the function
\(k\mapsto\delta(k^{-1})x\) is continuous and satisfies the compact-picture
covariance. Its class belongs to the induced space by
`toLp_mem_normalizedInductionSpace`. It has norm \(\|x\|\) because the
action preserves the norm and Haar measure on \(K\) has mass one.

The resulting linear isometry has closed range. For a smooth induced vector
its restriction to \(K\) has this form with \(x=F(1)\), so the range contains
the dense image of the smooth vectors. This proves surjectivity and gives
`ParabolicPair.fullLeviInductionEquiv`. Its inverse, which extends evaluation
at the identity, intertwines the action of \({}^{0}G\) with \(\delta\) under
the identification \({}^{0}G\simeq M\). On smooth vectors this is the covariance
identity \(F(g^{-1})=\delta(g)F(1)\), and continuity extends the identity
to the whole induced Hilbert space.
