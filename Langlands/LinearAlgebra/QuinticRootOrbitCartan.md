# Cartan matrix of a sum-zero quintic root orbit

`Langlands.LinearAlgebra.quinticRootOrbit_cartanA4` takes a finite reduced
symmetric root datum with torsion-free character module and a five-term
cyclic family of root indices whose coroots sum to zero. The first four
indices in one of the orders given by stepping by one or by two have
Cartan matrix \(A_4\).

The automorphism preserves the pairing, hence every row of the pairing
matrix is a cyclic translate of the first. Symmetry makes that row
\((2,a,b,b,a)\). Pairing the first root with the coroot sum gives
\(a+b=-1\). In a symmetric reduced root datum, both \(a\) and \(b\) lie
between \(-2\) and \(2\). If \(a=-2\), the first two roots are opposite,
so the pairing of the first and third roots would be \(2\) by comparing
with the second and third roots. This contradicts the row sum. If
\(b=-2\), stepping by two gives the same contradiction. Thus either
\((a,b)=(-1,0)\) or \((a,b)=(0,-1)\). The corresponding four-root chain
has the desired Cartan entries.
