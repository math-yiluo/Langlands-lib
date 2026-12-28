# The exponential and torsion factors in a rational diagram

For the compact decomposition in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.1, p. 147, and the product giving the matching point in §5.4, p. 152, fix a frame joining \(\gamma\) to \(\delta\). This calculation uses the inverse torus differential of §5.3, p. 151, in that frame.

`Joins.centralizes` proves that every geometric point of the connected fixed torus acts trivially by twisted conjugation on the match. In the original torus coordinates the assertion follows from the restriction of the pinned action and commutativity of the torus. The first transporter of the diagram then gives the assertion in the actual frame.

For `L : P.Logarithm I`, `vector` is the image of the lifted logarithm under the differential of the connected fixed torus inclusion into the Levi. `factor` is the corresponding rational group element. `exponential_factor` gives topological nilpotence and the exponential relation by naturality. `residual` removes this factor by left translation. `product` reconstructs the given point.

The proof of `joins` replaces the torus coordinate of the match by its product with the inverse of the lifted point in the torus. Its image on the endoscopic side removes exactly the unipotent factor. Rationality follows from the rational lift and the centrality of the two cocycles. The resulting frame therefore joins the residual point to the torsion target. `torsion` applies the torsion comparison to this new pair. `commute` applies `Joins.centralizes` in the same frame to show that the rational exponential factor centralizes the residual point. No integral position of the frame is used.
