# Construction of the split auxiliary extension

The theorem `Langlands.Stabilization.Local.SplitAuxiliary.split` proves
`Langlands.Stabilization.Local.SplitAuxiliary.Statement`, with no further
hypotheses. For a number field \(F\), a finite set \(S\) of finite places and
\(n\in\mathbb N\), it constructs a finite Galois extension \(K/F\) with
\([K:F]\ge n\) in which every place of \(S\) and every infinite place splits
completely. This generalizes the auxiliary extension in the remark of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.9, p. 1250, which asks for degree at least three and one completely split
place.

## Local prescriptions

The private lemma `prescription` chooses a local extension at each finite
place \(v\):

- for \(v\in S\), the completion \(F_v\) itself, with the identity
  \(F_v\)-algebra isomorphism;
- for \(v\notin S\), apply `Langlands.Global.numberFieldLocalDegreeMultiples`
  to the singleton \(\{v\}\) and the positive integer \(n+1\). This gives a
  finite Galois extension \(L/F\). Take a place \(w\) of \(L\) above \(v\)
  (`Langlands.Global.AdelicFunctoriality.placeAbove`). The completion \(L_w\)
  is Galois over \(F_v\)
  (`Langlands.Global.AdelicFunctoriality.isGalois_adicCompletion`), and
  \(n+1\) divides \([L_w:F_v]\), so \([L_w:F_v]\ge n\).

## Global extension

Since \(F\) has infinitely many finite places
(`Langlands.Global.numberField_finitePlaces_infinite`), choose a finite place
\(p\notin S\) and set \(A=S\cup\{p\}\). Prescribe the extensions above at the
places of \(A\), and the trivial extension \(F_t\) at every infinite place
\(t\). Let \(d\) be the supremum of the degrees of the prescribed extensions at
the places of \(A\). All prescribed degrees are then at most \(d+1\). The
infinite places need this bound too, since their prescribed degree is
\(1\le d+1\).

`Langlands.Stabilization.Local.uniformExtension` (Mœglin–Waldspurger X.3.6),
applied with the bound \(d+1\), gives a finite Galois extension \(K/F\). For
each place of \(A\) and each infinite place, every completion of \(K\) above it
is isomorphic, as an algebra over the completion of \(F\), to the prescribed
extension. The three conclusions of the statement follow:

- **Degree.** Let \(w\) be a place of \(K\) above \(p\). Then \(K_w\) is
  isomorphic to the extension prescribed at \(p\), so \([K_w:F_p]\ge n\).
  Since \(K/F\) is Galois, \([K_w:F_p]\) divides \([K:F]\)
  (`Langlands.Global.AdelicFunctoriality.localDegree_dvd`). Hence
  \([K:F]\ge n\).
- **Places of \(S\).** For \(v\in S\) and \(w\) above \(v\), compose the
  isomorphism \(K_w\cong F_v\) given by `uniformExtension` with the identity
  prescription. This is the required isomorphism, and every local degree
  \([K_w:F_v]\) equals \(1\). The finite local degree sum formula
  `Langlands.Global.AdelicFunctoriality.finiteLocalDegree_sum`,
  \(\sum_{w\mid v}[K_w:F_v]=[K:F]\), then says that the number of places
  above \(v\) is \([K:F]\).
- **Infinite places.** For each infinite place \(v\), `uniformExtension`
  gives \(K_w\cong F_v\) directly, for every \(w\) above \(v\).
  `Langlands.Global.AdelicFunctoriality.infiniteLocalDegree_sum` counts the
  places above \(v\) in the same way.
