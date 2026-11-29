# Finite conjugacy classes of regular Cartans

Let \(A\) be a finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field \(F\). `finiteRegularCartanClasses` gives a finite set of regular elements whose centralizers represent each regular Cartan conjugacy class exactly once. For each regular \(y\), there is a unique element \(x\) in the finite set such that a conjugate of \(y\) commutes with \(x\).

The centralizer of a regular element is a commutative reduced \(F\)-algebra of dimension at most \(\dim_F A\). There are finitely many such abstract algebra models. For each model there are finitely many conjugacy classes of its embeddings into \(A\), by classification of the corresponding modules over the tensor algebra. The ranges of these embeddings cover all regular Cartans up to conjugacy.

For regular \(x,y\), two Cartans are conjugate exactly when a conjugate of \(y\) commutes with \(x\). One direction uses the transport of centralizers. The other uses equality of the centralizers of commuting regular elements. Taking one regular element for each class of centralizers yields the finite set and its uniqueness property.

This proves the Cartan finiteness needed in Harish-Chandra's *Admissible invariant distributions on reductive \(p\)-adic groups*, §1.3, Lemma 1.8, for the unit group of a semisimple algebra.
