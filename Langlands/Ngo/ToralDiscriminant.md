# The reduced discriminant and the regular open

`Langlands.Ngo.ToralDiscriminantStatement` states the split part concerning
the divisor in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.10,
Lemma 1.10.1, printed p. 20, together with the regular locus of §1.1, pp. 8–9.
Use a finite reduced based root datum on full finite free lattices and a field
satisfying `GoodCharacteristic k b`. Put $B=\operatorname{Sym}_k(k\otimes_{\mathbb Z}X)$
and $A=B^W$. The discriminant $D$ in $A$ pulls back to the product of the
linear forms $\ell_i$ over **all** roots, including both signs.

The proposition requires $D$ to be a nonzerodivisor and $(D)$ to be radical
in $A$. These are the affine conditions giving a reduced effective Cartier
divisor. Its complement `toralRegular k P` in $\operatorname{Spec} A$ is dense
and nonempty. The preimage under `toralCover k P` is the meet of the basic
opens $D(\ell_i)$ in $\operatorname{Spec} B$, the complement of the root
hyperplanes. For a torus the empty product is one, the divisor is empty and
the regular open is the whole base. The assertion of radicality concerns the
ideal downstairs. Opposite roots give repeated factors upstairs.
