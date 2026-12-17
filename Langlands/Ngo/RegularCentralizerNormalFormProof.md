# Reduction of a regular element to toral plus partial principal form

`Langlands.Ngo.regularCentralizerNormalForm` proves
`RegularCentralizerNormalFormStatement`. Let \(k\) be algebraically closed
and let \(p\) be a split pinning of \(G\) with
`GoodCharacteristic k p.base`. Let \(X\) be a Lie element over \(k\) whose
centralizer `Lie.elementCentralizer G X` is represented by a group scheme
\(H\) of dimension \(r\), the rank of the character lattice of the pinned
torus. Write \(e\) for `principalPlus p`, the sum of the pinned simple root
vectors, and \(e_S\) for `partialPrincipalPlus p S`, the sum over a subset
\(S\) of the simple roots. The theorem produces \(v\in G(k)\), \(t\) in
`principalGrade p 0` and \(S\) with \([t,e_S]=0\) and
\(\operatorname{Ad}(v)(t+e_S)=X\). It also produces a group scheme
representing the centralizer of \(t+e_S\), of dimension \(r\).

Throughout, \(b\) is `Lie.adjointAction G`, a scheme action of \(G\) on
the Lie algebra scheme. By `Lie.adjointAction_act_vectorPoints` it
represents the adjoint action on points. For a point \(Y\) of the Lie
algebra, `fibreGroup b Y` is the stabilizer of \(Y\) under \(b\). The group
\(G\) is smooth, as a connected reductive group
(`p.isConnectedReductive.smooth`).

## Centralizers and stabilizer fibres

`centralizer_dim_eq_fibre`: if \(i\colon H\to G\) represents the
centralizer of \(X\), then \(H\) and `fibreGroup b X` have the same
topological Krull dimension. Base change of \(i\) along the identity of
\(k\) (`IsRepresentedBy.baseChange`) represents the base change of the
centralizer. By `Lie.elementCentralizer_fieldBaseChange` with \(E=k\), this
is the centralizer of the transported element
`Lie.kernelFieldExtension G X`. That element is the image of \(X\) under
`(Lie.kernelBaseChangeEquiv k k G k).symm`, because `lieKernelMap` along the
identity algebra map is the identity (`lieKernelMap_id`). By
`Lie.elementCentralizer_isRepresentedBy_fibre`, the inclusion of
`fibreGroup b X` represents the same subgroup functor.
`isoOfIsRepresentedBy` then gives an isomorphism of group schemes between
the base change of \(H\) and the stabilizer. The base change along the
identity of \(\operatorname{Spec}k\) is isomorphic to \(H\)
(`GroupScheme.baseChangeIdIso`). Isomorphic group schemes have
homeomorphic underlying spaces, hence equal dimensions (`group_dim_eq`).

`regular_conjugate_centralizer`: suppose \(\operatorname{Ad}(v)\,Y=X\).
Then the centralizer of \(Y\) has a closed representative \(H'\)
(`Lie.elementCentralizer_isClosedRepresentable`). Its dimension equals
that of `fibreGroup b X`. By `centralizer_dim_eq_fibre`, \(H'\) has the
dimension of `fibreGroup b Y`. The action \(b\) moves the point \(Y\) to
\(X\) by \(v\), and `existsUnique_transport` gives an isomorphism between
the stabilizers of \(Y\) and of \(X\). The Lie algebra scheme is separated,
as this lemma requires.

## The characteristic of a toral lift

By `chevalleyRestriction` there is a Chevalley restriction isomorphism
\(e_0\) from the adjoint invariants to the toral invariants. Let \(\chi\) be
the map `characteristicMapOf p` defined by \(e_0\). It satisfies
`IsCharacteristicMap p χ`.

`characteristic_lift` produces \(g\in G(k)\), \(t\) and \(S\) with
\(t\in\) `principalGrade p 0`, \([t,e_S]=0\),
\(\operatorname{Ad}(g)(t+e)=t+e_S\) and \(\chi(t+e)=\chi(X)\).

1. Evaluate the adjoint invariants at \(X\) and compose with
   \(e_0^{-1}\). This gives a \(k\)-point \(a\) of the toral invariants.
2. `standardToralLift` lifts \(a\) to a toral tangent vector \(\xi\) with
   coordinate point \(x\) (`IsToralTangent ξ x`), so that
   \(x\) restricted to the toral invariants is \(a\). It also gives a
   rational functional \(l\) on the character lattice. The functional
   \(l\) is nonnegative on the simple roots, and a root vanishes at \(x\)
   exactly when \(l\) vanishes on it.
3. Through `IsToralTangent ξ x`, the vanishing of a root at \(x\) is the
   vanishing of its differential at \(\xi\). So `rootElimination` applies
   to \(\xi\) and \(l\). With \(t\) = `toralVector p ξ`, it gives \(g\) and
   \(S\) with \(t\) of degree zero, \([t,e_S]=0\) and
   \(\operatorname{Ad}(g)(t+e)=t+e_S\).
4. The vector \(e\) lies in `principalGrade p 1`
   (`principalPlus_mem_principalGrade`). So the second part of
   `principalToralInvariants`, with \(n=1\), gives \(\chi(t+e)=\chi(t)\).
   The vector \(t\) is the image of \(\xi\) under the torus inclusion. By
   `IsCharacteristicMap.toral_eq`, \(\chi(t)\) is the image of \(x\) in the
   toral quotient. That image is the point \(a\), which by the definition
   of `characteristicMapOf` is \(\chi(X)\).

## Conjugating to the given element

`kostantSection` gives a Kostant section \(\varepsilon\) of \(\chi\). By
`regularOrbit`, the orbit of \(\varepsilon\) is a smooth surjection onto the
regular open `lieRegular p b` (`SmoothSectionOrbit`).

The element \(X\) lies in the regular open. Its stabilizer has dimension
\(r\), by `centralizer_dim_eq_fibre` and the hypothesis on \(H\). The third
part of `lieRegularGeometric` turns this into membership in
`lieRegular p b`. It applies in good characteristic to an action
representing the adjoint action, at the unique point of
\(\operatorname{Spec}k\). The element \(t+e\) lies in the regular open by
`toral_add_principalPlus_regular` from
`Langlands.Ngo.RegularCentralizerDegeneration`.

The two regular elements \(t+e\) and \(X\) have the same characteristic.
`SmoothSectionOrbit.adjoint_conjugate` gives \(w\in G(k)\) with
\(\operatorname{Ad}(w)(t+e)=X\). Put \(v=wg^{-1}\). Then
\[
 \operatorname{Ad}(v)(t+e_S)=\operatorname{Ad}(w)\operatorname{Ad}(g)^{-1}(t+e_S)
 =\operatorname{Ad}(w)(t+e)=X .
\]
Finally, `regular_conjugate_centralizer` with \(Y=t+e_S\) gives a closed
representative \(H'\) of the centralizer of \(t+e_S\). Its dimension is
that of `fibreGroup b X`, which is \(r\).

## Source

The statement formulates the Jordan reduction in the proof of
Proposition 2.3.1 of Ngô Bảo Châu, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), §2.3, p. 32
(`ngo-2010-fundamental-lemma-published`). There a regular geometric
element is written \(x=s+n\) with \(s\) semisimple, \(n\) nilpotent and
\([s,n]=0\). The Lean proof above does not use the Jordan decomposition.
It places the characteristic of \(X\) on a toral vector in standard
position, removes root vectors from \(t+e\) by root elimination, and
identifies \(X\) with \(t+e\) through the regular orbit of the Kostant
section (Ngô, Lemma 1.2.3).
