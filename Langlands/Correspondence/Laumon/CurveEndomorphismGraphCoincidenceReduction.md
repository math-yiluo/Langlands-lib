# Reduction of graph local terms to coincidence sections

The theorem `curveEndomorphismGraphPointLocalTermCoincidenceReduction` proves
`CurveEndomorphismGraphPointLocalTermCoincidenceReductionStatement` in
`CurveEndomorphismGraphCoincidence`. Its inputs identify the supported class
of a graph with a section class and give the multiplicity formula for
coincidence sections. The intersection and local-term formulas that motivate
these inputs are SGA 4½, Cycle §§2.1 and 2.3, and SGA 5, Exposé III, (4.12.1).

For a scheme \(X\) separated and of finite type over the base field,
`graphCoincidenceIso` constructs the isomorphism
\[
 L\Delta^* Rp_1^! \overline{\mathbf Q}_{\ell,X}
 \xrightarrow{\ L\Delta^*\psi\ }
 L\Delta^*(\overline{\mathbf Q}_{\ell,X}\boxtimes D_X\overline{\mathbf Q}_{\ell,X})
 \simeq \overline{\mathbf Q}_{\ell,X}\otimes D_X\overline{\mathbf Q}_{\ell,X}
 \xrightarrow{\ \operatorname{ev}\ } \omega_X.
\]
Here \(\psi\) is the isomorphism supplied by the graph comparison. Evaluation
is invertible by `ihomEvUnitIso`. Its proof uses the unit isomorphism
\(M \simeq [\mathbf 1,M]\) of a monoidal closed category and the left unitor.

The lemma `traceClass_ofGraph_eq_coincidenceSection` expands the trace class
through `Correspondence.traceClass_eq_supportedRestriction` and uses the
fixed-locus cartesian square `F.isPullback`. In that square the supported
restriction is the coincidence restriction. Naturality moves the map
\(R\sigma^!(\psi)\) through the exchange and turns it into
\(Ri_2^!(L\Delta^*(\psi))\), where \(\sigma\) is the graph section and \(i_2\)
is the leg over the diagonal. Functoriality joins it to the external-product
isomorphism and evaluation. The resulting composite is the coincidence
section read through `graphCoincidenceIso`.

For the curve \(C\), the first projection \(C\times_k C \to C\) is smooth of
relative dimension one by base change. Apply the coincidence formula to this
projection, the diagonal, the isomorphism above, and \(x\). This fixes the
factor \(c\) before the choice of endomorphism \(h\). For each \(h\), use the
graph section and the cartesian square of the given fixed locus. The equality
of Borel–Moore sections identifies their local terms on the given open and
closed part \(B\). The coincidence formula uses the same point \(b\) of
\(B\) and its same stalk length, so it gives the required equality.
