# The parabolic face data of a Levi cell row

`RationalLie.cellFace` proves `RationalLie.CellFaceStatement` of the module
`Langlands.Endoscopy.Weighted.CellFace`. The theorem carries the statement's
universe parameters in the statement's order. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

The statement concerns one index \(c\) of a `CellRow` \(B\) on the Levi
\(L = Z_G(\lambda)\) of the generic cocharacter \(\lambda\) of an integral
cocharacter \(\chi\) of a model \(M\) of \(G\). Given centralizer measures
\(m\), a quotient measure \(\nu\) and the regularity, centralizer and measure
inputs `A : B.Comparison c m ν`, it asks for `LieSumData.FaceData` of the
row `B.row` at \(c\), at the ambient point `B.image c`, with the lattice
`lattice M` and the extended vertices `A.Z`. Its differential must be
\(e\) = `Lie.targetMapLieHom (M.cellLeviHom χ) F`, its map of rational points
\(f\) = `rationalPoints.map (M.cellLeviHom χ)`, its unipotent subgroup the
rational points of `Dynamic.unipotent (M.genericCocharacter χ)`, its integral
level `M.integralPoints` and its unipotent Lie space `unipotentLie M χ`. These
are the data of the parabolic descent in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, pp. 146–147.

## The proof

The proof assembles the structure field by field. The construction follows
`leviDescentActual_of` in `Langlands.Endoscopy.Weighted.LeviDescentActualProof`,
which uses the same data as arguments of `leviDescent`. Here the Levi point is
`B.point c`, and `A` supplies the ambient inputs. The published proofs used
are `unipotentHaar`, `leviLatticeActual`, `leviLattice`, `leviBracket`,
`leviKillingPairing`, `leviDiscriminant`,
`UnipotentPushforward.unipotentPushforward` and
`LeviIwasawaProof.leviIwasawa`.

- `point` and `lattice` hold by definition: `B.image c` is \(e\) applied to
  `B.point c`, and the lattice `B.row.U` of the row is \(e^{-1}\) of
  `lattice M`.
- `equivariant` is `LeviDescentActual.smul_targetMapLieHom`, and `regular` is
  `A.regular`.
- `du` and `dn` are the Haar measures of `UnipotentHaarStatement` on the
  unipotent radical and on `unipotentLie M χ`. They give mass one to the
  integral points and to the lattice points. `volume` is the second of these
  normalizations. The lattice is open by the same statement, which gives
  `measurable`.
- `dk` is the restriction `A.dg.comap Subtype.val` of the ambient Haar
  measure to \(K\) = `M.integralPoints`. Since \(K\) is open,
  `Subtype.val` is a measurable embedding, and `A.mass` gives `prob`.
- `iwasawa` is `LeviIwasawaStatement` for the closed stabilizer \(H\) of
  `B.image c` in \(G(F)\) and the stabilizer \(H_L\) of `B.point c` in
  \(L(F)\). The equality `A.stabilizer_eq` gives both inclusions, `A.closed`
  the closedness and `A.push` the correspondence of the two centralizer
  measures. The quotient measures are compatible by `A.compatible` and
  `m.compatible c`. Its integrand is the coset of \(f(p_0)\,u\,k\) for the
  chosen representative \(p_0\) of the Levi coset \(p\), which is
  `leviCoset f H H_L _ (u k) p` by `LeviDescentActual.leviCoset_out`.
- `invariant` is `RationalLie.smul_mem_lattice`.
- `split` is `LeviLatticeStatement` applied to the additive subgroup with
  carrier `lattice M`, to \(e\) and to the two unipotent Lie spaces of
  \(\lambda\) and of the opposite cocharacter. `LeviLatticeActualStatement`
  gives the disjointness and the good position of the lattice.
- `change` is the change of variables \(u \mapsto \mathrm{Ad}(u^{-1})Z - Z\)
  at \(Z = e(l^{-1} x)\) for each \(l \in L(F)\), with \(x\) = `B.point c`.
  It is derived as in `leviDescentActual_of`. `LeviBracketStatement` and
  `LeviKillingPairingStatement` give the stability of the unipotent Lie spaces
  under \(\mathrm{ad}\,Z\) and their perfect Killing pairing. The centralizer
  inclusion `A.centralizer` moves from \(e(x)\) to \(Z\) because rational
  points act by Lie algebra automorphisms. `leviDiscriminant` then relates the
  discriminants of \(Z\) and \(l^{-1} x\) to the determinant of
  \(\mathrm{ad}\,Z\) on `unipotentLie M χ`. With the invariance of the
  discriminant under rational points, `UnipotentPushforwardStatement` at
  \(l^{-1} x\) gives the factor
  \(|D(x)|^{1/2} / |D(e x)|^{1/2}\).
- `weight` is `CellRow.vertices_factor`, and the four measurability fields
  are `CellRow.measurable`.

The specified differential, map of rational points, unipotent subgroup,
integral level and unipotent Lie space are the values given to the fields, so
the five equalities of the statement hold by `rfl`.

The proof raises `maxHeartbeats` to 800000, as `leviDescentActual_of` does.
The measurable-space instances on the unipotent radical and on its Lie algebra
come from the local instances of different modules. They agree only after
unfolding, and these checks are slow. The Haar and right-invariance instances
of the centralizer measures and the quotient measurable spaces are passed to
`LeviIwasawaStatement` explicitly, as `CellRow.Comparison.term` passes them to
`leviDescentActual`.
