# Composition of kernel and index ratios

The compact subgroup comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, leads to ratios of kernel orders to image indices. This module derives a cancellation rule useful both for homomorphisms of compact groups and for maps of character lattices after taking inertia coinvariants.

Let \(G\xrightarrow f H\xrightarrow g K\) be group homomorphisms. Put \(R=f(G)\) and \(N=\ker g\). Projection by \(f\) identifies the image of \(\ker(gf)\) with \(R\cap N\), with kernel \(\ker f\). Projection by \(g\) factors \([H:R]\) into \([N:R\cap N]\) and \([g(H):gf(G)]\). These assertions follow from `projected_index_factor`.

If either \([H:R]\) or \(|N|\) is finite, the factor \([N:R\cap N]\) is finite. Cancelling it proves `kernelIndexRatio_comp`, multiplicativity of the kernel order divided by the image index. The proof respects the zero convention for other infinite cardinalities. In a commuting square \(fs=tf\), if \(f\) has finite kernel and finite image index, its ratio is positive. Computing the ratio of the composite in both ways and cancelling this positive number proves `kernelIndexRatio_square`.

For maps of integral modules `linearRatio` is the kernel order divided by the order of the cokernel. `linearRatio_square` transports the result to this setting and `linearRatio_prod` proves multiplicativity for direct products using the product kernel and product index.
