# The Galois-compatible torus piece of the unramified Moy–Prasad comparison

The theorem `unramifiedCentralizerTorusGalois` proves
`UnramifiedCentralizerTorusGaloisStatement` of the module
`KPUnramifiedMoyPrasadQuotientStatements`. This is the torus step in Kaletha–Prasad's
proof of Theorem 13.5.1 (1).

Let \(F\) be a nonarchimedean local field and \(K=F^{\mathrm{ur}}\). Let \(L\) be an
apartment lift over \(K\) of parahoric building data of a group \(G\) over \(F\), and let
\(T\) be the centralizer torus of its building data, with inclusion \(j\colon T\to G_K\).
Assume \(0<r\le s\le 2r\), and that \(T\) is weakly induced or \(s\le r+1\). The theorem
gives a surjective homomorphism from \(j(T(K)_r)\) onto
\(dj(\mathfrak t(K)_r)/dj(\mathfrak t(K)_s)\) with kernel \(j(T(K)_s)\). This homomorphism
commutes with every \(\sigma\in\operatorname{Aut}(K/F)\), which acts on \(G_K(K)\) by
`rationalConjugate` and on \(\operatorname{Lie}(G_K)\) by `genericLieGaloisConjugate`.

## Inputs

The proof uses three published comparisons for an \(F\)-torus \(S\) with \(S_K\) in place
of \(T\):

- `minimalCongruentMoyPrasadGalois` (module `TorusFiltration.MoyPrasadGaloisProof`) proves
  `MinimalCongruentMoyPrasadGaloisStatement`. For \(0<r<s\le r+1\) and \(s\le 2r\), its
  second part gives a quotient isomorphism
  \(T(K)_r/T(K)_s\simeq\mathfrak t(K)_r/\mathfrak t(K)_s\) that commutes with
  \(\operatorname{Gal}(K/F)\) on representatives. This is the corrected KP Proposition
  B.10.17.
- `minimalCongruentMoyPrasadOfWeaklyInduced` (module `TorusFiltration.WeaklyInducedMoyPrasad`)
  is the comparison for weakly induced \(T\) and \(0<r\le s\le 2r\), used for KP
  Proposition B.6.9.
- `minimalCongruentMoyPrasadOfWeaklyInduced_galois` (module
  `TorusFiltration.WeaklyInducedMoyPrasadGalois`) proves
  `WeaklyInducedMoyPrasadGaloisStatement`, which states that the weakly induced comparison
  commutes with \(\operatorname{Gal}(K/F)\) on representatives.

The private theorem `unramifiedCentralizerTorusGalois_of_comparisons` derives the target
from the first and third results, stated as hypotheses. `unramifiedCentralizerTorusGalois`
supplies the published proofs and the published weakly induced comparison.

## Descent of the centralizer torus

The special torus of the apartment lift is defined over \(F\). Its centralizer has a
closed subgroup representative \(S\) over \(F\), chosen as in
`KPMinimalCongruentMoyPrasadGaloisInvariance` with `fieldCentralizerRepresentability` and
`torusCentralizer_baseChange`. Base change of the centralizer functor identifies \(S_K\)
with \(T\), and the identifying isomorphism commutes with the inclusions into \(G_K\).
`IsTorus.of_baseChange` shows that \(S\) is a torus. Functoriality along the isomorphism
and its inverse identifies the minimal congruent point subgroups
(`minimalCongruentPoints_map_iso`) and Lie lattices (`map_minimalCongruentLie_le` in both
directions) at both depths.

## Choice of the intrinsic comparison

The theorem `exists_torusComparison` chooses the comparison for \(S_K\):

- If \(T\) is weakly induced, weak inducedness transports across the isomorphism, and the
  proof uses `minimalCongruentMoyPrasadOfWeaklyInduced` with
  `minimalCongruentMoyPrasadOfWeaklyInduced_galois`.
- If \(s\le r+1\) and \(r<s\), it uses the equivariant comparison of
  `minimalCongruentMoyPrasadGalois`.
- If \(s\le r+1\) and \(r=s\) (`exists_equalDepthComparison`), both intrinsic quotients
  are singletons, so the comparison is the unique map. Point stability at depth \(r\)
  comes from `minimalCongruentGaloisStable`. For Lie stability, the proof uses the strict
  comparison at depths \(r\) and \(d=r+\min(r,1)\), which satisfies \(r<d\le r+1\) and
  \(d\le 2r\). By surjectivity, some point maps to the class of any prescribed depth-\(r\)
  Lie vector. Equivariance for these representatives places the conjugate of the vector
  in the depth-\(r\) lattice.

## Transport to the images in \(G_K\)

The inclusion \(S_K\to G_K\) is injective on points and on the dual-number kernel that
defines the Lie algebra. The point map identifies the depth-\(r\) group with its image.
The differential gives the same identification for the Lie lattice. It also induces an
isomorphism of the Lie quotients, because it carries the deeper term onto the deeper
image. `transportTorusComparison` works with plain groups and modules. It composes inverse
point transport, the point quotient projection, the intrinsic torus comparison and Lie
quotient transport. Each map is surjective, and the kernel is the image of the depth-\(s\)
point subgroup.

The inclusion is defined over \(F\), so `rationalConjugate_naturality` makes point
transport compatible with conjugation. `Lie.kernelBaseChangeLinearEquiv_target` and
`lieKernelTargetLinear_map` give the same compatibility on Lie vectors. Pull a related pair
of representatives back to \(S_K\), conjugate there, and transport forward. This gives the
required memberships and the equality in the image quotient.

The statement writes \(F^{\mathrm{ur}}\) through the abbreviation `UnramifiedClosure F`,
while the transported comparison uses the inertia-fixed field directly, and the two carry
differently named instance proofs. The proof unfolds the image comparison predicate and
closes the goal with `with_reducible exact`. In the same way, the private predicate
`TorusComparisonEquivariant` writes the Lie action through
`GenericLie.equiv O (T).toGrp`, so that both intrinsic comparisons match it at reducible
transparency.

## Sources

- Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach*, Cambridge
  University Press, 2023. The proof of Theorem 13.5.1 (1) is on printed pp. 475–476
  (PDF pp. 506–507). Proposition B.6.9 is on printed pp. 673–675 (PDF pp. 704–706),
  and Propositions B.10.16 and B.10.17 are on printed pp. 694–695 (PDF pp. 725–726).
  Registered source `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Kaletha and Prasad, *Corrections and additions*, version of 1 November 2024, p. 50.
  The added Remark B.10.15 addresses Galois stability of the models.
  Registered source `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.

Section 4 of [MoyPrasadStatements.md](TorusFiltration/MoyPrasadStatements.md) explains the
additional bound \(s\le 2r\) in the corrected range of B.10.17.
