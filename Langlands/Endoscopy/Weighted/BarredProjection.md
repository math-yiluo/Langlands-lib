# Projection to the barred parameter

`BarredProjectionStatement` separates the three surjections of J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, §6.3 (15), p. 163 and the corresponding product on p. 165 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`). The component calculation is the one used there by analogy with §1.6 (2), p. 110.

`BarredProjection D K B` uses the dual tori for $G$, $\bar G$ and $\bar G_{\rm sc}$ respectively. Its maps on characters are $i:Y_K\to Y_D$ for the inclusion of the fixed lattice and $j:Y_B\to Y_K$ for the inclusion of the barred coroot lattice. Only the given integral maps and their indicated effects on real directions enter the statement. The maps on complex points are `τ`, `adjoint` and their composite `τad`.

Write $F=Z_{\widehat M}^{\widehat\theta,\Gamma}$. Write $R,L$ for the fixed centres of $\widehat{\bar R},\widehat{\bar L}$ and $R_{\rm ad},L_{\rm ad}$ for those of their images in $\widehat{\bar G}_{\rm ad}$. The data require that $F$ be cut out by integral character equations, that both pairs of barred centres have compatible standard Levi presentations, and that restriction along $j$ carry the two spaces of real directions onto the corresponding adjoint spaces. `Spans` says the directions of $R$ are the sum of the directions of $L$ and those coming from $F$ via restriction along $i$. In the application this is the sum obtained from (14) in common coordinates.

The conclusion `Surjections` is surjectivity of each arrow in
$$
 F^0\longrightarrow R^0/L^0\longrightarrow R_{\rm ad}^0/L_{\rm ad}^0
 \longrightarrow R_{\rm ad}/L_{\rm ad}.
$$
`OntoCenterQuotient` gives the inclusions defining a quotient map and requires each target representative to differ from some image by an element of the denominator. The conclusion also gives
$$
 R_{\rm ad}=L_{\rm ad}\,\widehat\tau_{\rm ad}(F^0).
$$
If $\widehat\tau_{\rm ad}$ sends all of $F$ into $R_{\rm ad}$, the same formula holds with $F$ in place of $F^0$, as needed to lift parameters before testing ellipticity.
