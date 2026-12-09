# The unramified height multiplier at a finite place

For a finite place \(v\), a complex parameter \(\nu\), and a lift \(x\)
in the factor of the adelic cover at \(v\), the height of the image of
\(x\) in the adelic cover is the local unramified Iwasawa multiplier
evaluated at its linear projection. The parameter in position \(i\) is
the idele norm of the one-place uniformizer raised to \(\nu_i\).

The proof places the upper triangular and integral compact factors of a
local Iwasawa decomposition at \(v\). Their images give an adelic Iwasawa
decomposition whose diagonal ideles are powers of the one-place
uniformizer. Taking the idele norms of those powers gives the powers of
the local parameters in `kpUnramifiedIwasawaMultiplier`.

The comparison implements the unramified deformation at a finite place
that occurs in the local evaluation of the adelic standard intertwining
integral (§II.1, pp. 109–110). [Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/).
