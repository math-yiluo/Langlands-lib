# Rational characters and orthogonality to the split center

Let $T$ be a maximal split torus in a connected reductive group $G$ over a field. Write $V$ for its real cocharacter space and $C$ for the common kernel of the relative roots. Restrict each rational character of $G$ to $T$ and evaluate on a vector of $V$. This gives a linear map

$$V \longrightarrow \operatorname{Hom}(X^*(G)_F,\mathbb R).$$

`CentralApartmentPairingStatement` asserts that its restriction to $C$ is bijective. For any choice of Euclidean coordinates on $V$ whose metric is invariant under rational normalizers of $T$, the kernel of the full map equals $C^\perp$.

This is a derived comparison for descent. It relates `relativeCentralDirections`, defined by the roots, to `BruhatTits.Cartan.restrictionEvaluation`, defined by rational characters. The split component realizes the central directions, and the relative Weyl action relates character restriction to orthogonal projection. Quantifying over the metric allows the comparison to be applied with a metric induced from a larger group.
