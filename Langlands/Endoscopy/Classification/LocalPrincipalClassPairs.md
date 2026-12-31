# Pairing the orbits meeting two cosets

`Descent.ClassCover.pairs` turns a rational class cover into the equivalence
of contributing indices required by `Descent.Pairs`, assuming
`StrictOrbitStatement`. It works with arbitrary index types.

Write \(S=Vh\) for the support of the Levi test and \(a(m)=i(zm)\).
The Haar scale and the volume of the compact open subgroup are nonzero,
so the test is nonzero exactly on \(S\). The strict orbit hypothesis
identifies the contributing ambient orbits with those meeting \(a(S)\).

For each Levi index meeting \(S\), choose the ambient mate from forward
coverage. The chart intertwines conjugation after the central shift.
Indeed, for \(u\in M\) and \(m^u=u^{-1}m\tau(u)\), the chart laws and
centrality of \(z\) give \(a(m)^{i(u)}=a(m^u)\). Thus the chosen ambient orbit
meets \(a(S)\), and the second part of the strict orbit hypothesis supplies transport for this pair.

If two Levi indices have the same mate, choose \(m,m'\) in \(S\),
one from each orbit. Their translated images
are both conjugate to the ambient representative. The identity
\(i(mh^{-1})i(zh)=a(m)\) puts the images in \((K\cap i(M))i(zh)\).
By `LeviDescent` the conjugator lies in the chart image, and injectivity
of the chart implies Levi conjugacy of \(m,m'\). Distinctness on \(S\)
now gives injectivity of the choice.

For surjectivity take a contributing ambient index with a representative
\(a(m)\), \(m\in S\). Reverse coverage gives a Levi index conjugate to
\(m\). Its chosen ambient mate is conjugate to the same \(a(m)\), so
distinctness on \(a(S)\) identifies the two ambient indices. The resulting
equivalence retains both the prescribed relation and the transport data.
