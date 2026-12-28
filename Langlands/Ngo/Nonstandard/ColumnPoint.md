# Compatible geometric points for the column comparison

This is a derived change-of-base lemma for the residue representations
and cap classes used in the setting of Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 7.7.4. Let $g:Y\to X$ send $y$ to $x$.
Assume the underlying topological spaces of both schemes are Noetherian.
Suppose the residue field extension is algebraic.

An isomorphism $e:\overline{\kappa(x)}\to\overline{\kappa(y)}$ above the
residue inclusion gives `restrictClosureAut` by sending $\tau$ to
$e^{-1}\tau e$. This fixes the smaller field and respects multiplication.
`restrictClosureAut_square` records the corresponding square on spectra,
taking account of contravariance.

`capSections.pointIso_respects` works for a geometric lift and any group
homomorphism making these squares commute. To verify the intertwining,
write both fibres as evaluations over algebraically closed fields.
`fieldTransport_pull` carries an automorphism through the change of
fields, and `fieldPull_base` carries it through the comparison for
successive pullbacks. The resulting composite is the fibre comparison
`capSections.pointIso`.

For `exists_residueComparison` the algebraic extension allows the
algebraic closure of the larger field to serve as an algebraic closure
of the smaller one. Choose an isomorphism over the smaller field and
apply the two calculations, together with `pointIso_pullsGerms` for the
same lift. Thus one comparison for all modules respects both germs and
residue actions. For an open immersion `exists_openComparison` obtains
residue compatibility directly from the induced residue field
isomorphism and `residuePointIso_square`.
