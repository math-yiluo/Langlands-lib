# Frames over a section of the orbit map

`sectionOrbitFrames` proves `SectionOrbitFramesStatement`. This is the
local calculation for the gerbe described in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §2.2, expressed for a general action satisfying
the orbit hypotheses.

Pull back the smooth surjection \(p:G\times C\to R\) along the map
\(\varphi:P\to R\). The resulting scheme \(V\) is fppf over the test
scheme by composition with the torsor. Its two projections give a point
\(x\) of \(P\) and a pair \((g,d)\). Applying the invariant and using
`sectionOrbit_comp` identifies \(d\) with the pullback of \(c\).
Consequently \(i\varphi(x)=g\cdot\varepsilon(c)\), so equivariance makes
\(g^{-1}\cdot x\) a frame. This proves `exists_sectionFrame`.

On any test scheme a translate of a frame is again a frame precisely
when the translating element fixes \(\varepsilon(c)\). The lemma
`mem_range_fibreInclusion_iff` expresses this as membership in the
stabilizer. The comparison for successive pullbacks gives
`sectionFrame_smul_iff` with the group pulled back from \(C\).
For two frames the torsor property gives a unique translating element
of the ambient group. It lifts by this criterion. The lift is unique
because the comparison is an isomorphism and the stabilizer inclusion
is a monomorphism.
