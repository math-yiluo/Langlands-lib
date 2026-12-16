# Finiteness of rational conjugacy classes of maximal tori

`Langlands.GroupScheme.maximalTorusRationalConjugacyFiniteness` proves
[`MaximalTorusRationalConjugacyFinitenessStatement`](MaximalTorusRationalConjugacyFinitenessStatement.md)
in every universe. Given a characteristic-zero nonarchimedean local field
\(F\) and a connected reductive group \(G/F\), the theorem gives a finite
family of embedded maximal tori over \(F\). Each maximal torus over \(F\)
is conjugate to a family member by a point of \(G(F)\), with an isomorphism
of the source groups over \(F\). Repetitions are allowed. Both the group
and its maximal tori may be nonsplit.

## Source and scope

David Renard, *Représentations des groupes réductifs p-adiques*, French version
of 9 July 2026, §V.2.1, printed p. 104 (PDF p. 110), paragraph on maximal tori.
The registered source is `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
Renard uses \(G\) for the rational points and states the characteristic-zero
condition on the finiteness assertion. The next sentence concerns conjugacy
of maximal split tori. The reference to [42] is for the section as a whole.
The proof here uses Galois cohomology.

## Proof

[Existence of a maximal torus](../Torus/ExistenceProof.md) applies because
\(G\) is smooth and affine. Fix one embedding \(i:T\to G\) over \(F\),
put \(K=\overline F\), and write \(\Gamma=\operatorname{Aut}_F K\).
Every maximal torus embedding \(j:S\to G\) over \(F\) has a transporter
\(g\in G(K)\) from \(i_K\) to \(j_K\) by the existence clause of
[`maximalTorusTransporterDescent`](MaximalTorusTransporterDescentProof.md).

The differences \(g^{-1}\sigma(g)\) lie in the normalizer of \(i_K\).
Project them to the quotient of normalizer by centralizer points. Over
\(K\) the centralizer is the image of the maximal torus, and the quotient
is finite by [`finite_geometricWeylGroup`](TorusWeylGaloisAction.md).
The coefficient action on this quotient is trivial on the fixing subgroup
of one finite intermediate field. Each projected function is a crossed
homomorphism trivial on the fixing subgroup of a possibly different finite
intermediate field. Consequently `finite_realizedTorusWeylCocycles` follows
by `realizedTorusWeylCocycles_subset` from
[`Langlands.LocalField.finiteGaloisCocycles`](../../LocalField/FiniteGaloisCocyclesProof.md),
which counts actual functions with this action.

For a fixed realized function, choose an embedding \(j_0:S_0\to G\) and a
transporter \(h\) giving it. For every other transporter \(g\) giving the
same function, the Galois differences of \(gh^{-1}\) lie in the image of
\(S_0(K)\). The comparison
[`maximalTorusWeylFibre_local`](MaximalTorusWeylFibreProof.md) uses rational descent
and finiteness of \(H^1(F,S_0)\) to obtain a finite family meeting every
rational conjugacy class in this fibre. The theorem
[`IsMaximalTorus.hasFiniteGaloisH1`](LocalTorusH1FinitenessProof.md)
supplies this finiteness for the chosen maximal torus \(S_0\), with its
own \(F\)-structure.

Finally [`hasFiniteMaximalTorusConjugacyClasses_of_weyl_fibres`](RealizedTorusWeylCocycles.md)
combines the families using the dependent sum of their finite index types.
It reindexes the sum by `Fin n` and retains the associated embeddings and
`SubgroupConjugate` witnesses. Only realized functions enter this step.

## Use

With the field instances of the statement, `G` over `F` and
`hG : IsConnectedReductive G`, the term
`maximalTorusRationalConjugacyFiniteness F G hG` has type
`HasFiniteMaximalTorusConjugacyClasses G`. The following extracts the
family and its two properties in a proof.

```lean
obtain ⟨n, T, j, hj, hcover⟩ := maximalTorusRationalConjugacyFiniteness F G hG
```

For `a : Fin n`, `hj a` proves maximality. Given a further embedding
`i : S.toGrp ⟶ G` and `hi : IsMaximalTorus i`, the term `hcover S i hi`
gives `∃ a, SubgroupConjugate i (j a)`.
