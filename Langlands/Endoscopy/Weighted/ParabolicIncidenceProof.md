# Compactness modulo the Levi from a contracting radical: the proof

`Langlands.Endoscopy.Weighted.Unramified.parabolicIncidenceStatement` proves
`ParabolicIncidenceStatement.{u,v,w,s,e}` (module
`Langlands.Endoscopy.Weighted.ParabolicIncidence`) at arbitrary universes. The
theorem has no hypotheses; its type is exactly the statement.
[Target statement](ParabolicIncidence.md) ·
[Radical bounds](RadicalBound.md) ·
[Proof of the radical bounds](RadicalBoundProof.md)

The theorem combines three lemmas of this module with
`radicalBound` (module `Langlands.Endoscopy.Weighted.RadicalBoundProof`),
which proves `RadicalBoundStatement`. Only its second component,
`ConjugationBoundStatement`, is used. Conjugation is the right conjugation
`B.conj g x` $=g^{-1}xg$ of `TwistedSpace`; in particular `B.conj k⁻¹ x`
$=kxk^{-1}$.

## Compact incidence

`compactIncidence_of_conjugationBound` derives
`CompactIncidenceStatement.{u,v,w,s}` from
`ConjugationBoundStatement.{u,v,w,s}`. Fix the data of the statement and a
compact $T\subset X$.

1. Twisted conjugation $(g,x)\mapsto g^{-1}xg$ is jointly continuous because
   both actions of the topological twisted space are. The Levi inclusion
   $\iota$ is continuous: it is the closed chart
   $(y,n)\mapsto n\,\iota(y)$ of `ContractingRadical` restricted to $n=1$.
2. The set $T'=\{kxk^{-1} : k\in K,\ x\in T\}$ is compact, as the image of
   $K\times T$ under a continuous map.
3. `ConjugationBoundStatement` applied to $T'$ gives a neighborhood $U_0$ of
   $c$ and compact sets $L\subset Y$, $A\subset G$ such that $\pi(y)\in U_0$,
   $n\in N$ and $n^{-1}\iota(y)n\in T'$ imply $y\in L$ and $n\in A$.
4. Since $C$ is locally compact (`local_compact_nhds`), there is a compact
   neighborhood $U\subset U_0$ of $c$. This $U$ is the neighborhood of the
   conclusion.
5. In $U\times Y\times G\times G$ let $S$ be the set of $(a,y,n,k)$ with
   $y\in L$, $n\in A$, $k\in K$, $n\in N$, $\pi(y)=a$ and
   $(nk)^{-1}\iota(y)(nk)\in T$. It is the intersection of the compact set
   $U\times L\times A\times K$ with three closed sets: $N$ is closed, $C$ is
   Hausdorff and $\pi$, $\iota$ are continuous, and $T$ is compact in the
   Hausdorff space $X$, hence closed. So $S$ is compact.
6. The incidence set `parabolicIncidence B ι π H T U` equals the image of $S$
   under the continuous map $(a,y,n,k)\mapsto(a,Hnk)$; the projection
   $G\to H\backslash G$ is continuous (`leftQuotient_isOpenQuotientMap`).
   An element of the image lies in the incidence set with $g=nk$. Conversely
   let $(a,Hg)$ be incident through $y$, so $\pi(y)=a$ and
   $g^{-1}\iota(y)g\in T$. Write $g=mnk$ with $m\in H$, $n\in N$, $k\in K$.
   The hypothesis on classes gives $y'$ with $\pi(y')=\pi(y)=a$ and
   $\iota(y')=m^{-1}\iota(y)m$. Then
   $g^{-1}\iota(y)g=k^{-1}\bigl(n^{-1}\iota(y')n\bigr)k$, so
   $n^{-1}\iota(y')n\in T'$, and step 3 gives $y'\in L$ and $n\in A$, as
   $a\in U\subset U_0$. Hence $(a,y',n,k)\in S$, and its image is $(a,Hg)$
   because $g(nk)^{-1}=m\in H$.

The incidence set is therefore compact.

## The two applications

`sliceIncidence_of_compactIncidence` derives
`SliceIncidenceStatement.{u,v,s,e}` from
`CompactIncidenceStatement.{u,u,u,s}`. It applies the latter to the ambient
twisted space `R.space`, the inclusion `D.incl`, the class map `O.π`, the
subgroup `D.M`, the compact subgroup `R.measure.K` and the hyperspecial coset
`R.coset`, which is compact as the image of `R.measure.K` under the continuous
chart at `R.point`. For $m\in M$ put $m'=$ `D.groupEquiv.symm` $(m^{-1})$.
`LeviSlices.conjugation` gives $\iota(m'\cdot x)=m^{-1}\iota(x)m$ and
`OrbitalSpace.invariant` gives $\pi(m'\cdot x)=\pi(x)$; this is the
hypothesis on classes. `LeviSlices.incidence U` is by definition the set
`parabolicIncidence R.space D.incl O.π D.M R.coset U`, so it is a compact
space. Its first projection is continuous with values in the Hausdorff space
$U$, hence proper (`Continuous.isProperMap`).

`unitIncidence_of_compactIncidence` derives
`UnitIncidenceStatement.{u,v,w,s,e}` from
`CompactIncidenceStatement.{u,v,s,e}`, applied at the class $c=\pi(y)$ to the
compact coset $T_0=\{k\cdot o : k\in K\}$ of the twisted unit with origin
$o$, which contains the support of `U.test B`. For $m\in H$ put
$m_0=j^{-1}(m)$ and $y'=$ `D.conj` $m_0\,y$. The two intertwining hypotheses
give $\iota(y')=m^{-1}\iota(y)m$, and invariance of $\pi$ under `D.conj`
gives $\pi(y')=\pi(y)$. The statement gives a neighborhood $V$ of $\pi(y)$
with compact incidence set; its image under the second projection is the
compact set $T\subset H\backslash G$ of the conclusion. If
`U.test B (B.conj g (ι y))` is nonzero then $g^{-1}\iota(y)g\in T_0$, so
$(\pi(y),Hg)$ is incident through $y$, and $Hg\in T$.

## Assembly and universe levels

`parabolicIncidenceStatement` uses `CompactIncidenceStatement` at three
universe levels, each obtained from `ConjugationBoundStatement` at the same
levels by `compactIncidence_of_conjugationBound`: `{u,v,w,s}` for the first
component, `{u,u,u,s}` for the slices, since `Ordinary` and `OrbitalSpace`
place `R.G`, `R.X` and `O.X` in the first universe of `Tests`, and
`{u,v,s,e}` for the twisted unit, whose Levi space and class space have
universes `s` and `e`.

The auxiliary lemma `parabolicIncidence_conj_one` records that conjugation by
the identity is the identity.

## Source

The statement page cites Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, II.1.2, pp. 185–186, II.1.5, pp. 194–196 and
II.4.5, pp. 304–305. The Lean proof implements the argument sketched on that
page: absorb the Levi component into the point, enlarge the target by the
compact set $K$, bound the point and the radical coordinate by
`ConjugationBoundStatement`, and take the continuous image of a compact set.
