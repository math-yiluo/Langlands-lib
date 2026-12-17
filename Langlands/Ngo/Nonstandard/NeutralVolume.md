# Equal volumes for smooth models with connected special fibres

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, the comparison before Theorem 1.12.7 matches Haar measures on the regular centralizers. Corollary 8.2.10 uses the volume of the integral points of the neutral Néron model. The following sufficient criterion for comparing those volume factors is derived from the behaviour of a pair of homomorphisms under reduction.

Let $M,N$ be smooth affine integral models of commutative groups $J,K$ over a nonarchimedean local field $F$. Suppose both special fibres are connected and $p:J\to K$, $q:K\to J$ extend to the models. Suppose both composites are multiplication by $n$ with $n$ invertible in the residue field. Then `volume_eq_of_powerComparison` proves

$$
  dt(M(\mathcal O_F))=du(N(\mathcal O_F))
$$

for measures matching via $p$. Integral points are taken as subgroups of generic points. The Lean statement uses affine generic groups locally of finite type for the topology and Haar measures.

* `congruenceOfPowerComparison` restricts the maps to the first congruence subgroups and evaluates the power identities there. By `CongruenceComparison.volume_eq_iff`, equal integral volumes are then equivalent to equal orders of the special fibres over the residue field.
* `special_card_of_powerComparison` uses the Lie lattice comparison to obtain a special-fibre isogeny. The finite-field count theorem for smooth connected affine sources identifies the two orders. No surjectivity on rational points is required.
* `PreservesUnramifiedPoints` tests a generic homomorphism after extension to the maximal unramified field. For smooth models `powerComparison_iff` shows that the two integral extensions can equivalently be required in this form, by the unramified smooth homomorphism extension theorem.
