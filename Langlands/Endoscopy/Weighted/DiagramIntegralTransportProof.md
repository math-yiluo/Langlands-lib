# Proof of the integral transporters for the tori of an unramified diagram

`diagramIntegralTransport` proves
[`DiagramIntegralTransportStatement`](DiagramIntegralTransport.md). For a fixed local field
\(F\) of characteristic zero the whole argument is `diagramIntegralTransport_of`; the final
theorem only abstracts over \(F\). Write \(\mathcal O=\mathcal O_F\),
\(O=\mathcal O_{F^{\rm nr}}\) (`fixedFieldIntegers F`), \(\bar F\) for the separable closure
(`SeparableClosure F`, algebraically closed since \(F\) is perfect) and \(j=d\circ\pi:C\to H\).

## The model of the simply connected cover

`relativeDerivedGroup` gives the integral derived subgroup \(j_D:\mathcal D'\to M\): a closed
normal subgroup, reductive with semisimple geometric fibres, whose fppf quotient is a relative
torus. Its generic fibre is the derived subgroup of \(H\)
(`isDerivedSubgroup_fieldFiber_of_semisimple_torusQuotient`), hence isomorphic to \(D\).
Over the strictly Henselian rings the simply connected central covers exist
(`exists_simplyConnectedCentralCover_of_strictlyHenselian`), so
`localSimplyConnectedCentralCover_of_strictlyHenselian` provides a reductive \(\mathcal C\)
with simply connected geometric fibres and a central isogeny \(p:\mathcal C\to\mathcal D'\)
whose generic fibre is \(\pi\) up to the identification above. The universal property of
simply connected central covers (`simplyConnectedCentralCoverUniversalProperty`) identifies the
generic fibre of \(\mathcal C\) with \(C\); this is the model \(L\), with the model homomorphism
\(\varphi=j_D\circ p:L\to M\) extending \(j\).

The map \(\varphi\) is finite composed with a closed immersion, hence universally closed, and
therefore satisfies the existence part of the valuative criterion
(`UniversallyClosed.eq_valuativeCriterion`). This gives the two preimage equalities:
`IntegralModel.Hom.comap_integralPoints_of_universallyClosed` over \(\mathcal O\), and
`unramifiedUnit_eq_comap_inf_of_existence` (module
[`DiagramUnramifiedComap`](DiagramUnramifiedComap.md)) over \(O\).

## The two tori

Let \(T,S\) be maximal tori of \(H\) with reductive models mapping to \(M\), and let
\(U,V\subset H(\bar F)\) be the images of their geometric points.
`exists_coverTorus` (module [`DiagramCoverTorus`](DiagramCoverTorus.md)) gives closed fibrewise
maximal relative tori \(i_1:T_1\to L\), \(i_2:T_2\to L\) such that \(c\in C(\bar F)\) satisfies
\(j(c)\in U\) exactly when the corresponding point of \(L(\bar F)\) lies in \(i_1(T_1(\bar F))\),
and likewise for \(V\) and \(i_2\). By `exists_central_mul_coverPoint` (module
[`DiagramCentralDecomposition`](DiagramCentralDecomposition.md)) every \(x\in H(\bar F)\) is a
product \(z\,j(c)\) with \(z\) central in \(H(\bar F)\) and lying in both \(U\) and \(V\).

## The first assertion

`exists_unramifiedPoint_conj_torus_iff` (module
[`UnramifiedTorusConjugacy`](UnramifiedTorusConjugacy.md)) gives \(g\in L(O)\) whose image
conjugates \(i_1(T_1(\bar F))\) onto \(i_2(T_2(\bar F))\). Let \(h_0\in C(\bar F)\) correspond to
the image of \(g\); it lies in `unramifiedUnit L` by `mem_unramifiedUnit_iff`. The group
lemma `map_conj_eq_of_forall_mem_iff` turns the conjugation of the preimages of \(U\) and \(V\)
into \(j(h_0)Uj(h_0)^{-1}=V\), using the central decomposition.

## The second assertion

Let \(x\in H(\bar F)\) conjugate \(U\) onto \(V\) and write \(x=z_0\,j(c_0)\) with \(z_0\)
central. Conjugation by \(j(c_0)\) is conjugation by \(x\) (`conj_mul_central`), so
\(j(h_0^{-1}c_0)\) normalizes \(U\); through the dictionary of `exists_coverTorus`, the point of
\(L(\bar F)\) given by \(h_0^{-1}c_0\) normalizes \(i_1(T_1(\bar F))\).
`exists_unramifiedPoint_conj_eq_of_normalizes` gives \(n\in L(O)\) whose image \(n'\in C(\bar F)\)
satisfies \(n'c'n'^{-1}=(h_0^{-1}c_0)c'(h_0^{-1}c_0)^{-1}\) for every \(c'\) with
\(j(c')\in U\). Then \(h=h_0n'\) lies in `unramifiedUnit L` (it corresponds to \(gn\in L(O)\)),
and conjugation by \(h\) agrees with conjugation by \(c_0\) on the preimage of \(U\). The group
lemma `conj_eq_of_forall_conj_eq`, again using the central decomposition, shows that
conjugation by \(j(h)\) agrees on \(U\) with conjugation by \(z_0\,j(c_0)=x\).

The remaining declarations of the module (`conj_central_mul_left`, `conj_mul_central`,
`mem_of_mul_mem_left`) are elementary identities in groups used by the two group lemmas.
