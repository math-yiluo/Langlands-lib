# Multiplication in the commutant coordinates of the Howe recurrence

Let \(F\subseteq D\subseteq M\subseteq K\) be a tower of fields. Choose
upper \(F\)-coordinates on \(K\) and bases of \(M/D\) and \(K/M\). The
lower coordinates are given by the resulting tower basis over \(D\),
reindexed to the chosen matrix rank. The commutant chart identifies the
\(D\)-linear elements of the upper general linear group with the lower
general linear group.

`howeFactorizationRecurrenceCoordinates` shows that restricting a
multiplication matrix from \(M\) to \(D\) and lifting it through this
chart gives the matrix of multiplication by the same field unit in the
upper coordinates. The proof compares the linear actions in the
transported tower basis. This is the coordinate identity underlying the
centralizer transport in
[Waldspurger (1991), *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, VII.2](https://doi.org/10.4153/CJM-1991-049-5).

For regular semisimple multiplication matrices,
`exists_multiplicationMatrix_of_mem_glCentralizer` shows that every matrix
in the centralizer is multiplication by a field unit. The regular
matrix centralizer algebra expresses the commuting matrix as a
polynomial in the given multiplication matrix. Evaluating that
polynomial in the field gives a nonzero element because the commuting
matrix is invertible.
