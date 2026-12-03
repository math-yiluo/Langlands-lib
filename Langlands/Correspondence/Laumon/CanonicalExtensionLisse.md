# Extending a lisse sheaf from a punctured end

`exists_lisse_upperStar_puncturedEndToGm` takes an arithmetic lisse
\(\overline{\mathbf Q}_{\ell}\)-sheaf \(V\) on the punctured henselian trait
at an end of \(\mathbf G_m\) over a finite field \(k\), with
\(\ell\ne\operatorname{char} k\). It gives a lisse sheaf \(F\) on
\(\mathbf G_m\) whose pullback to the punctured trait is isomorphic to
\(V\) and whose monodromy is tame at the opposite end. This is the
sheaf formulation of the Katz–Gabber extension used by Laumon in Théorème
(2.2.2.2) and the paragraph following it, printed p. 157.
[Laumon 1987](https://www.numdam.org/item/PMIHES_1987__65__131_0/)

The proof chooses a retraction using `katzGabberRetraction` and applies
`canonicalExtension` to the continuous field monodromy of \(V\).
`canonicalExtensionMonodromy` gives the tameness and the isomorphism
between the monodromy of the pullback and the monodromy of \(V\).
Full faithfulness of `fieldMonodromyFunctor`, from
`ladicFieldMonodromyStatement`, lifts that isomorphism to the lisse sheaves.
