# Descent of a local Galois subfield

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.9, p. 1250, choose an intermediate extension corresponding
to the local subgroup fixing \(E_0\). In
`Langlands.Stabilization.Local.LocalSubfield.Statement` the fields
\(E,S,K\) stand for the book's \(E',E_0,E\), respectively. The base
\(F\) is taken after passage to the decomposition field.

Let \(E/F\) be a finite Galois extension of number fields. Let \(w\)
be the unique place over \(v\), and suppose that \(S\) is an
intermediate field of \(E_w/F_v\) Galois over \(F_v\). Then there is a
number field \(K\) with compatible inclusions \(F\to K\to E\) such that

* \(K/F\) is Galois and \([K:F]=[S:F_v]\).
* The place \(t\) below \(w\) in \(K\) is the only place of \(K\)
  over \(v\).
* An element of \(E\) belongs to the image of \(K\) if and only if
  its image in \(E_w\) belongs to \(S\).
* There is an \(F_v\)-algebra isomorphism \(K_t\simeq S\) taking each
  element of \(K\) to its image under \(K\to E\to E_w\).

The assertion covers finite and infinite places. The membership
criterion explains how a field of definition descends. If splitting
data are described by elements of \(E\) whose images lie in \(S\),
these elements already lie in the image of \(K\). The assertion
concerns the fields and their embeddings, leaving the choice of the
splitting data to the application.
