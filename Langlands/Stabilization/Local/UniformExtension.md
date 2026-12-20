# Uniform realization of local Galois extensions

`Langlands.Stabilization.Local.UniformExtensionStatement` states the lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.3.6, printed p. 1170 (PDF p. 609),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Let \(F\) be a number field. At each place \(v\) in a finite set, prescribe a
finite Galois extension \(K_v/F_v\) of degree at most \(d\). The conclusion is
that a single Galois number-field extension \(K/F\) satisfies
\[
[K:F]\le d!,\qquad K_q\simeq_{F_v} K_v
\quad\text{for every prescribed }v\text{ and every }q\mid v.
\]
In the application in X.3.7 (pp. 1170–1171), prescribing the trivial extension
at the distinguished place leaves its local field unchanged at every lift.
The bound on the global degree is independent of the number of other places.

`S` and `T` are the finite and archimedean parts of the prescribed set,
with local fields `E s` and `D t` respectively. A finite place is a nonzero
prime ideal of the ring of integers. At such a place the base algebra on the
upper completion uses `AdelicFunctoriality.FiniteExtension.completionMap`.
At an infinite place it uses the completion map induced by the lying-over
relation on absolute values. The isomorphisms are over the indicated
completions. This expresses the source's equality independently of any choice
of common algebraic closure. No equality of numerical absolute values under
changes of local normalization is imposed. The degree parameter is a natural
number, allowing zero for the empty prescription.
