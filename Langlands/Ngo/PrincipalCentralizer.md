# Paths from the centre in the principal nilpotent centralizer

`Langlands.Ngo.PrincipalCentralizerContractionStatement` concerns a split
pinned connected reductive group over an algebraically closed field \(k\)
with `GoodCharacteristic k p.base`. Put \(e=\sum_{a\in\Delta}e_a\) using
the nonzero simple root vectors of the pinning. For every \(v\in G(k)\),
put \(x=\operatorname{Ad}(v)e\). Each \(g\in C_G(x)(k)\) admits a morphism
\[
  f:\mathbb A^1_k\longrightarrow C_G(x),\qquad f(1)=g,\quad f(0)\in Z_G(k).
\]
The path may depend on the point. Its value over \(k[X]\) must belong to
`Lie.elementCentralizer G x.toMul`, the subgroup functor defined by the
actual adjoint equation on all affine refinements. Evaluation uses the two
algebra maps sending \(X\) to one and zero. At zero the functor `center G`
tests commutation after arbitrary change of test scheme. In particular,
for any `IsSchemeTheoreticCenter z` this condition is membership in the
range of `z` on that test. For a torus the pinned sum is zero and constant
paths suffice.

This is an intermediate statement for the nilpotent case of Ngô §2.3.
Since the affine line is connected, the two endpoints belong to the same
connected component. Obtaining a principal representative of a given regular
nilpotent orbit, passing from points to all components, and the reduction
from a general regular element are separate steps. This file states the
path assertion without proving it.

## Mathematical origin

The path formulation combines the centralizer factorization with a
cocharacter argument. In the pinned case the factorization writes a
centralizing point as a central point times a point of the positive
unipotent subgroup fixing \(e\). The cocharacter `p.positiveGm` pairs with
every root by `p.positiveScale` times its height. It contracts the unipotent
factor and acts by one scalar on the entire sum \(e\) over the punctured
line. Thus conjugation preserves the stabilizer there, and closedness
extends this condition across zero. Conjugating back by \(v\) preserves
the central endpoint. The path conclusion and its formulation for
connected reductive groups are derived here from this argument.

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.1–1.2,
  pp. 8–9 (height bound and pinned sum), §2.3, Proposition 2.3.1 and
  Corollary 2.3.2, p. 32 (component assertions),
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Springer, *Some arithmetical results on semi-simple Lie algebras*,
  Lemma 5.3 and Theorem 5.9(b)–(c), pp. 137–138, treat the Lie algebra
  of a semisimple group. Theorem 4.11, p. 134, cited in Ngô, treats the
  corresponding unipotent **group** elements.
  `springer-1966-arithmetical-semisimple-lie-algebras`, SHA-256
  `4060ddaed90b130d6fbaf5f3e8acf17f580e1ce64329f94c5db1e0275c3636a1`.
* Springer–Steinberg, *Conjugacy classes*, III.3.5 and III.3.7,
  E-62 (p. 228), give the simple-root criterion and centralizer
  factorization with connected unipotent part in good characteristic.
  Compare III.1.14, E-54 (p. 220), for the group version.
  `springer-steinberg-1970-conjugacy-classes`, SHA-256
  `7663e2b8835029bbb77cb2dea0b43592472eb4e40df1e85db83cbcac1a5b6b6e`.
