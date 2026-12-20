# Diagonal weights on the spectral coefficient space

`Langlands.Ngo.Hitchin.spectralPresentation` proves
`SpectralPresentationStatement` for every scheme $Y$ and every list of
positive weights $w$ of length $n$. The construction works also for the
empty list.

For a test scheme $p:Z\to Y$, let $e_Z$ be the bijection on global
sections induced by the canonical isomorphism
$p^*\mathcal O_Y\simeq\mathcal O_Z$ (`pullbackUnitIso`). The proof
composes `Spectral.points` with a change of index from `Fin n` to
`ULift (Fin n)` and applies $e_Z^{-1}$ in each coordinate. Thus the
resulting equivalence $c_Z$ satisfies
\[
  e_Z(c_Z(x)_i)=\operatorname{Spectral.points}(Z,n,x)_{i.\mathrm{down}}.
\]

For $f:W\to Z$ over $Y$, `unitComparison` identifies the two ways of
passing from $f^*p^*\mathcal O_Y$ to $\mathcal O_W$ by
`pullbackUnitComposition`. The lemma `unitSection_map` evaluates this
identity on a pulled section. Pullback of a module morphism commutes with
pullback of sections, and the final restriction at the top open is the
identity. By `pullbackUnitAdjunction` the remaining map on functions is
`f.left.appTop`. Hence
\[
  e_W(\operatorname{PulledSection.map}(f,s))=f^*(e_Z(s)).
\]
Injectivity of $e_W$ and `Spectral.points_natural` now give naturality of
$c$. For homogeneity, apply $e_Z$ to the desired equality. The formula for
`Spectral.dilation` multiplies the coordinate by $r^{w(i.\mathrm{down})}$, and
`Scheme.Modules.Hom.app_smul` gives the same factor on the module side.

The free sheaf indexed by `ULift (Fin 1)` is a coproduct of one copy of
$\mathcal O_Y$. The isomorphism `coproductUniqueIso` transports local
rank one to $\mathcal O_Y$ via `IsLocallyFreeOfRank.ofIso`. Its inverse
after `pullbackUnitIso` gives a free presentation of every summand on the
same finite étale surjective cover $\mathrm{id}_Y$.

For the weights $i+1$, `SpectralPresentationStatement.hasSplitPresentation`
therefore gives the split presentation of `Spectral.coefficientBundle D n`.
The implication `SpectralPresentationStatement.sectionSpace` additionally
uses `SectionSpaceStatement` to obtain the affine space of sections on a
proper scheme over a field.
