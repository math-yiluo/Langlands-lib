# Open restriction of a trace on a point fibre

Let \(j\colon Z\hookrightarrow Y\) be an open immersion and \(f\colon Y\to X\)
a separated finite-type morphism over a field. Given \(t\colon Rf_!K\to M\),
its restriction to \(Z\) is the map

\[
 R(f\circ j)_!j^*K \;\simeq\; Rf_!Rj_!j^*K
 \;\longrightarrow\; Rf_!K \;\xrightarrow{t}\; M.
\]

`openRestrictedTrace_homEquiv` identifies its exceptional mate with the
restriction of the mate of \(t\). This follows from the composition formula for
adjunctions and the open-immersion comparison \(j^!\simeq j^*\).

Let \(z\) be a rational point of \(Z\) over \(x\) in \(X\). Suppose the fibre
of \(Z\to X\) at \(x\) is the point \(z\), with second projection the identity.
The base change \(b\) of \(j\) then includes this point as an open subscheme of
the fibre of \(f\). `pointSheetInclusion` is the composite from the coefficient
on this sheet to the compactly supported direct image of the whole fibre. It is
induced by the open counit for \(b\).

`PointTracePastingStatement` identifies the pullback of the restricted trace
with inclusion of this sheet, inverse compact-support base change for \(f\),
and pullback of \(t\). `openRestrictedTrace_include_point` proves the formula
by vertical pasting of compact-support base change. The base-change identity
for the open counit is the exchange identity for the open adjunction. Naturality
of base change moves that counit across the base-change map, and the inverse
base-change map then cancels its forward map.

`openRestrictedMate_pointFibre` identifies the point-fibre counit applied to
the restricted exceptional mate with the left side of the pasting statement.
It uses `pointFibreTraceMate` for the composite \(f\circ j\). These identities
hold for arbitrary bounded constructible coefficients and a trace morphism
between them, with the coefficient and characteristic hypotheses of the
compact-support operations.
