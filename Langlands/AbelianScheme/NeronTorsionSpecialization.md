# Specialization of rational geometric torsion in a Néron model

At each positive level invertible in the original DVR, rational geometric
torsion over `L` injects into the corresponding torsion of the geometric
special fibre of the supplied Néron model. The construction extends generic
points through finite étale point fields and uses the open diagonal of the
étale torsion scheme for reduction injectivity.

`nonempty_geometricTorsion_specialization` first restricts from geometric
points to rational points using the surjectivity in
`HasRationalGeometricTorsion`. A chosen rational antecedent is killed by
the same integer because the spectrum map of a field extension is an
epimorphism. The base-change point adjunction identifies these rational
points with `L`-valued points of the original generic fibre.

`exists_extend_neron_point_of_finiteEtale` then extends the image of each
point of the generic torsion scheme to the model over `W`. Separatedness of
the model and dominance of the generic point of the reduced trait show
that the extension is killed by the same integer. Restricting extensions
back to `L` recovers their original points, so the choice gives an
embedding.

The diagonal of the étale torsion scheme is an open immersion. If two
integral torsion sections agree on the closed point, the preimage of the
diagonal under the pair of sections is an open containing the closed
point of a local spectrum, and hence all of the spectrum. Thus reduction
is injective. An embedding of the residue field of `W` into the algebraic
closure of the original residue field exists over that residue field by
separability. Precomposing with its spectrum map preserves injectivity.
The base-change point adjunction identifies the result with the stated
level of the actual geometric special fibre.

The specialization route is that of the diagram in Bosch, Lütkebohmert and
Raynaud, *Néron Models* (1990), §7.4, Theorem 5, printed pp. 183–184
(PDF pp. 190–191), and uses the étaleness input of §7.3, Lemma 2. The
registered source is `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
