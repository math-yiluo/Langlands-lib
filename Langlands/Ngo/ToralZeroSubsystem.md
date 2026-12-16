# The roots vanishing at a toral Lie point

`Langlands.Ngo.ToralZeroSubsystemStatement` concerns a reduced root datum
with a finite set of roots, a finite Weyl group \(W\), a finite free
character lattice \(X\) and a choice of simple roots \(\Delta\). Let
\(k\) be a field in which \(|W|\) is a unit. A toral Lie point is
specified by an additive map \(t:X\to k\).

There exist \(w\in W\) and an additive functional \(\ell:X\to\mathbb Q\)
such that \(\ell\) is nonnegative on \(\Delta\) and for every root
\(\alpha\),
\[
 t(w\alpha)=0\quad\Longleftrightarrow\quad\ell(\alpha)=0
 \quad\Longleftrightarrow\quad
 \alpha\in\operatorname{span}_{\mathbb Z}
 \{\beta\in\Delta\mid t(w\beta)=0\}.
\]
Thus the new vanishing subsystem consists of the roots of a standard
Levi.

This is a root datum lemma motivated by Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §2.3, p. 32. The proof of Proposition 2.3.1
passes to the centralizer of the semisimple part. For a semisimple part
in a torus, the roots whose differentials vanish on it describe the
root spaces that centralize it. The lemma puts their indices in standard
position using the Weyl order hypothesis, even in positive characteristic.
