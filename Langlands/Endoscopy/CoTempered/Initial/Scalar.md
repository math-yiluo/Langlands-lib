# Applying the initial comparison to the scalar equation

This application uses the starred equation of Corollary 6.5.2, pp. 118–119, and the calculation on pp. 122–129 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (`agikms-2410-13504-v3-pdf`).

`checkScalar` assumes the spectrum conditions, a punctured-neighborhood comparison of the ratio with the product of zeta blocks, and the finite comparison in the same-type case. It specializes `initialSign_extension` to the residue cardinality of the field of the factors. In the other-type case parity gives product one, and transport along the equality of the marked ambient packet members identifies the ambient value with the value of a character at zero. The odd residual generator is also trivial. This yields `StarData.Equation`.

`checkSameType` supplies the finite comparison in the same-type case from a compatible `Setting`, its derivative and highly non-tempered inputs, the character formula at an intermediate tempered member and the actual almost supercuspidality and Jacquet inputs. The parabolic system uses the topology of the field of the factors and the inducing representation of `StarData`. `initialBlocks_of_almost` supplies the block conditions. `initialSign_eq` computes the product. In the odd case `initialResidual_of_intermediate` translates the formula on p. 124.

These are conditional applications. In particular the analytic comparison, packet identifications and consequences of Appendix C in `InitialJacquetInputs` remain hypotheses.
