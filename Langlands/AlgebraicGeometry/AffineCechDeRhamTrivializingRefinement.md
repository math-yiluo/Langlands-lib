# Finite affine refinements on which line bundles have frames

`exists_trivializingRefinement` states: if the scheme \(X\) is quasi-compact,
\(W\) is an affine open cover of \(X\) and \(L_k\) (\(k\in\kappa\), \(\kappa\)
finite) are line bundles on \(X\), then there are a finite affine open cover
\(V\) of \(X\) and an assignment \(\beta\) with \(V_i\subseteq W_{\beta(i)}\) for
every chart, such that every \(L_k\) has a frame on every chart of \(V\)
(a `CoverTrivialization`).

For each point \(x\), the chart of \(W\) containing \(x\) chosen by the cover
and the trivializing neighbourhoods of the \(L_k\) at \(x\)
(`LineBundle.trivializingOpen`) have a finite intersection containing \(x\),
which contains an affine open neighbourhood of \(x\). By quasi-compactness
finitely many of these affine opens cover \(X\); `affineCoverOfOpens` makes them
an affine open cover. The frame of \(L_k\) on a chart is the frame of the chosen
local trivialization (`LocalFrame.ofIso`) restricted to the chart.

## Refinements stable under two involutions

`LocalFrame.ofInvolution` turns a frame of the pullback \(g^*L\) along an
involution \(g\) (\(g\circ g=\mathrm{id}\)) on an open \(V\) into a frame of
\(L\) on \(g^{-1}(V)\): pull the frame back along \(g\) and use
\(g^*g^*L\cong(g\circ g)^*L=L\) (`Scheme.Modules.pullbackComp`,
`Scheme.Modules.pullbackId`).

Let \(\sigma_1,\sigma_2\) be commuting involutions of \(X\), and let \(W\) be an
affine open cover with commuting involutive chart assignments \(\tau_1,\tau_2\)
such that \(\sigma_k\) maps \(W_j\) into \(W_{\tau_k(j)}\). For
\(b=(b_1,b_2)\in\{0,1\}^2\) write \(g_b=\sigma_1^{b_1}\sigma_2^{b_2}\)
(`involutionWord`) and \(t_b=\tau_1^{b_1}\tau_2^{b_2}\) (`chartWord`); each
\(g_b\) is an involution, and \(g_b^{-1}(W_j)\subseteq W_{t_b(j)}\)
(`involutionWord_preimage_le`).

`exists_symmetricTrivializingRefinement` produces, for a line bundle \(L\) on a
quasi-compact \(X\), a finite affine open cover \(V'\) refining \(W\) by an
assignment \(\rho\), chart assignments \(\tau_1',\tau_2'\) for
\(\sigma_1,\sigma_2\) on \(V'\) with \(\rho\circ\tau_k'=\tau_k\circ\rho\), and
frames of \(L\) on \(V'\). Take a finite affine refinement \(V\) of \(W\) on
which the four line bundles \(g_b^*L\) have frames
(`exists_trivializingRefinement`), and let \(V'\) consist of the affine opens
\(g_b^{-1}(V_i)\), indexed by \((i,b)\). The refinement assignment is
\(\rho(i,b)=t_b(\beta(i))\), the chart assignments change \(b_1\), respectively
\(b_2\), and \(\sigma_1^{-1}g_{(1-b_1,b_2)}^{-1}(V_i)=g_b^{-1}(V_i)\)
(`comp_involutionWord_fst`, `comp_involutionWord_snd`). The frame of \(L\) on
\(g_b^{-1}(V_i)\) is `LocalFrame.ofInvolution` of the frame of \(g_b^*L\) on
\(V_i\).
