# Torus defects and comparison of root lengths

## Setting and statements

Fix a split pinning \(p\) of an affine group scheme \(G\) over a field
\(k\), Chevalley Lie data \(D\) on its based root datum, a Chevalley model
\(M\) of \(D\) over \(k\) and a Steinberg rank \(r\). Write
\(\pi\) = `pinnedSteinbergProjection p M r` for the homomorphism from the
Steinberg group to the rational points of \(G\). In the Steinberg group,
\(x_\alpha(t)\) is the root generator, \(w_\alpha(a) =
x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\) the Weyl word and
\(h_\alpha(a) = w_\alpha(a)w_\alpha(-1)\) the torus word. The pairing
`p.rootDatum.pairing β α` is \(\langle\beta,\alpha^\vee\rangle\).

`PinnedSteinbergDefect.defect p M r α a b` is the torus defect
\(d_\alpha(a,b) = h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\)
(`SteinbergGroup.torusDefect`) as an element of the kernel of \(\pi\).
It is defined for every root and every rank branch.

The following results assume that \(\pi\) is a universal central extension
(`IsUniversalCentralExtension`). This hypothesis includes surjectivity of
\(\pi\), which the proofs use to lift rational points.

- `conj_torusWord_rootGenerator`:
  \(h_\alpha(a)x_\beta(t)h_\alpha(a)^{-1} =
  x_\beta(a^{\langle\beta,\alpha^\vee\rangle}t)\).
- `rootGenerator_eq_commutator`: if \(a^2\ne1\), then
  \(x_\alpha(t) = [s, y]\) for any \(s\) with \(\pi(s) = \pi(h_\alpha(a))\)
  and any \(y\) with \(\pi(y) = \pi(x_\alpha(t/(a^2-1)))\).
- `conj_rootGenerator`: let \(v^2\ne1\). If the projection of
  \(g\) conjugates \(\pi(h_\alpha(v))\) to \(\pi(h_\beta(v))\) and
  \(\pi(x_\alpha(t))\) to \(\pi(x_\beta(ct))\) for all \(t\), then
  \(g\) conjugates \(x_\alpha(t)\) to \(x_\beta(ct)\).
- `defect_eq_of_conjugation`: let \(v^2\ne1\). Suppose that the projection of
  \(g\) carries the coroot points of \(\alpha\) to those of \(\beta\), the
  root line of \(\alpha\) to that of \(\beta\) with scalar \(c\), and the
  root line of \(-\alpha\) to that of \(-\beta\) with scalar \(c^{-1}\).
  So \(g\) lifts a rational point that carries the coroot and the two root
  lines of \(\alpha\) to those of \(\beta\) with reciprocal scalars. Then
  \[
  d_\alpha(a,b) = d_\beta(a,c)^{-1}d_\beta(b,c)^{-1}d_\beta(a,b)d_\beta(ab,c).
  \]
  `map_defect_of_conjugation` evaluates this identity under a homomorphism
  \(\varphi\) to Milnor \(K_2\). If \(Q(\beta^\vee)=Q(\alpha^\vee)\), the
  formula \(\varphi(d_\beta(a,b)) = \{a,b\}^{Q(\beta^\vee)}\) at \(\beta\)
  gives the same formula at \(\alpha\).
- `commutator_torusWord_torusWord`:
  \([h_\alpha(a),h_\beta(b)] =
  d_\beta(b,a^{\langle\beta,\alpha^\vee\rangle})^{-1}\), with
  \([x,y] = xyx^{-1}y^{-1}\).
- `map_defect_of_unit_pairing`: if \(\langle\beta,\alpha^\vee\rangle=\pm1\),
  the Milnor formula at \(\alpha\) gives the Milnor formula at \(\beta\).
- `map_defect_of_long`: the Milnor formula at every root that satisfies
  the long-root criterion below gives it at every root.
- `map_defect_of_long_simple`: suppose that \(k\) has a unit \(v\) with
  \(v^2\ne1\). Let \(Q\) be a `WeylInvariantQuadraticForm` on the
  cocharacter lattice and let \(\varphi\) be a homomorphism from the kernel
  of \(\pi\) to `MilnorK2 k`. If
  \(\varphi(d_i(a,b)) = \{a,b\}^{Q(i^\vee)}\) at every long simple root
  \(i\), the same formula holds at every root.
- `exists_normalized_kernelHom`: let \(Q\) be a `WeylInvariantQuadraticForm`.
  Suppose that the based Cartan matrix is indecomposable and that
  \(v^2\ne1\). Let `SteinbergGroup.HasMatsumotoKernel`
  hold for \(\pi\) at the long simple roots with some symbol map
  \(c\colon k^\times\times k^\times\to A\). Let `milnor` be a homomorphism
  \(A\to\) `MilnorK2 k` sending each \(c(a,b)\) to \(\{a,b\}\). Then some
  homomorphism \(\varphi\) from the kernel to `MilnorK2 k` satisfies
  \(\varphi(d_\alpha(a,b)) = \{a,b\}^{Q(\alpha^\vee)}\) at every root
  \(\alpha\).
- `SymplecticSteinbergK2.toMilnorK2` is the homomorphism from the
  symplectic cocycle group `SymplecticSteinbergK2 k` to `MilnorK2 k`
  that sends `symbol a b` to the Milnor symbol \(\{a,b\}\)
  (`toMilnorK2_symbol`). With it, or with the identity of Milnor
  \(K_2\), `exists_normalized_kernelHom` applies to both symbol groups in
  Matsumoto's theorem.

A root \(\alpha\) is *long* when
\(\lvert\langle\beta,\alpha^\vee\rangle\rvert \le
\lvert\langle\alpha,\beta^\vee\rangle\rvert\) for every root \(\beta\).
The long simple roots in `map_defect_of_long_simple` and
`exists_normalized_kernelHom` are the simple roots that satisfy this
criterion. For any root-positive form with squared root lengths \(\ell\),
\(\langle\beta,\alpha^\vee\rangle\ell(\alpha) =
\langle\alpha,\beta^\vee\rangle\ell(\beta)\). The criterion therefore says
that \(\ell(\beta)\le\ell(\alpha)\) for every root \(\beta\) that is not
orthogonal to \(\alpha\). In particular, every root is long when there is
only one root length. Nothing in the module assumes a bound on the number
of root lengths. The only assumption on \(k\) is a unit whose square is not
\(1\).

## Proofs

**Defects lie in the kernel.** The projection carries \(h_\alpha(a)\) to
the coroot point \(\alpha^\vee(a)\), which is multiplicative in \(a\).

**Torus words act by characters.** Universality lifts each automorphism
of the rational point group uniquely (`IsUniversalCentralExtension.liftAut_unique`).
Conjugation by \(h_\alpha(a)\) and the character action at
\(\alpha^\vee(a)\) both lift conjugation by \(\alpha^\vee(a)\). The latter
is `pinnedSteinbergTorusAction_eq_liftAut`. So the two automorphisms
agree. `SteinbergGroup.characterAction` scales \(x_\beta(t)\) by the
value of \(\beta\) at \(\alpha^\vee(a)\), which is
\(a^{\langle\beta,\alpha^\vee\rangle}\). This gives
`conj_torusWord_rootGenerator`. The same identification and the
character action on torus words give
\(h_\alpha(a)h_\beta(b)h_\alpha(a)^{-1} =
h_\beta(ba^n)h_\beta(a^n)^{-1}\) with \(n=\langle\beta,\alpha^\vee\rangle\).
Hence `commutator_torusWord_torusWord` holds.

**Commutator characterization of root generators.** Since
\(\langle\alpha,\alpha^\vee\rangle = 2\), additivity of \(x_\alpha\) gives
\([h_\alpha(a), x_\alpha(y)] = x_\alpha((a^2-1)y)\). Put
\(y = t/(a^2-1)\). In a central extension a commutator depends only on the
images of its two entries (`IsCentralExtension.commutatorElement_eq_of_map_eq`).
So \(x_\alpha(t)\) is the commutator of any lifts of
\(\pi(h_\alpha(a))\) and \(\pi(x_\alpha(t/(a^2-1)))\). This is
`rootGenerator_eq_commutator`. For `conj_rootGenerator`, write
\(x_\alpha(t)\) as such a commutator with \(a=v\) and conjugate by \(g\).
The conjugates lift \(\pi(h_\beta(v))\) and
\(\pi(x_\beta(ct/(v^2-1)))\). The same characterization at \(\beta\)
identifies their commutator with \(x_\beta(ct)\).

**Transport along conjugation.** Apply `conj_rootGenerator` to the pair
\((\alpha,\beta)\) with scalar \(c\). Apply it also to
\((-\alpha,-\beta)\) with scalar \(c^{-1}\). The hypothesis on coroot
points at \(-\alpha\) follows from the one at \(\alpha\) because
\((-\alpha)^\vee(a) = \alpha^\vee(a^{-1})\). Conjugation by \(g\) then sends
\(w_\alpha(t)\) to \(w_\beta(ct)\), so it sends
\(h_\alpha(t) = w_\alpha(t)w_\alpha(-1)\) to
\(w_\beta(ct)w_\beta(-c) = h_\beta(tc)h_\beta(c)^{-1} =
d_\beta(t,c)^{-1}h_\beta(t)\). The defect \(d_\alpha(a,b)\) is central, so
conjugation by \(g\) fixes it. Substituting these three expressions and
moving the central defects to the front gives `defect_eq_of_conjugation`.
For `map_defect_of_conjugation`, bilinearity of the Milnor symbol gives
\(\{a,c\}^{-n}\{b,c\}^{-n}\{ab,c\}^{n} = 1\) with \(n = Q(\beta^\vee)\).

**Long positive and opposite roots.** For a positive root \(\alpha\),
`exists_rootRankOne_eq_conj_simple` in
`Langlands.GroupScheme.SplitExistence.SteinbergPoints` gives a simple root
\(i\), an element \(w\) of the Weyl group with \(w(i) = \alpha\) and a
rational point \(n\) normalizing the torus with Weyl element \(w\), whose
conjugation carries the normalized rank-one homomorphism `rootRankOne i` to
`rootRankOne α`. The proof uses only the equation \(w(i) = \alpha\) and the
conjugation of rank-one homomorphisms. Conjugation by
\(n^{-1}\) therefore carries the diagonal, upper and lower unipotent
images at \(\alpha\) to those at \(i\) with scalar \(c = 1\). A lift of
\(n^{-1}\) exists because the universal central extension \(\pi\) is
surjective. The Weyl element preserves
all Cartan pairings, so \(i\) is long if \(\alpha\) is. Weyl invariance of
\(Q\) gives \(Q(i^\vee) = Q(\alpha^\vee)\). Transport from \(i\) proves
the formula at \(\alpha\). For a negative root \(-\alpha\), the image
\(n\) of the standard Weyl matrix under `rootRankOne α` inverts the
diagonal and exchanges the upper and lower lines with scalar \(-1\).
Invariance of \(Q\) under the reflection in \(\alpha\) gives
\(Q((-\alpha)^\vee) = Q(\alpha^\vee)\). Transport along \(n\) proves the
formula at \(-\alpha\). The long-root criterion is unchanged under
replacing \(\alpha\) by \(-\alpha\). So the formula at the long simple
roots gives it at every long root.

**Unit pairings.** Write \(m = \langle\alpha,\beta^\vee\rangle\) and
\(n = \langle\beta,\alpha^\vee\rangle\) with \(n^2 = 1\). Since
\([x,y]^{-1} = [y,x]\), `commutator_torusWord_torusWord` in both orders
gives \(d_\beta(a,b) = d_\alpha(b^n,a^m)^{-1}\). Apply \(\varphi\) and the
formula at \(\alpha\). Bilinearity and skew symmetry of the Milnor symbol
turn the right side into \(\{a,b\}^{mnQ(\alpha^\vee)}\). For a
Weyl-invariant \(Q\), the polarization \(B\) satisfies
\(B(\alpha^\vee,y) = Q(\alpha^\vee)\langle\alpha,y\rangle\)
(`polarBilin_coroot`). Symmetry of \(B\) gives
\(mQ(\alpha^\vee) = nQ(\beta^\vee)\), so
\(mnQ(\alpha^\vee) = n^2Q(\beta^\vee) = Q(\beta^\vee)\).

**The length argument by a maximal counterexample.** For
`map_defect_of_long`, use the squared lengths \(\ell\) of the canonical
root-positive form `posRootForm ℤ`. Suppose the formula fails somewhere,
and choose a failing root \(\beta\) of maximal \(\ell\) in the finite root
index set. It is not long, so some root \(\alpha\) has
\(\lvert\langle\alpha,\beta^\vee\rangle\rvert >
\lvert\langle\beta,\alpha^\vee\rangle\rvert\). Consider the finite table of
pairs of Cartan integers of a reduced crystallographic root pairing
(`pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed`). It forces
\(\langle\beta,\alpha^\vee\rangle = \pm1\). The length equation
\(\langle\alpha,\beta^\vee\rangle\ell(\beta) =
\langle\beta,\alpha^\vee\rangle\ell(\alpha)\) gives
\(\ell(\alpha) > \ell(\beta)\). By maximality the formula holds at
\(\alpha\), and `map_defect_of_unit_pairing` transfers it to \(\beta\), a
contradiction. `map_defect_of_long_simple` combines this with the long
positive and opposite cases.

**The common long-coroot exponent.** For an indecomposable based Cartan
matrix, all long simple roots \(i\) have the same value \(Q(i^\vee)\).
Let \(a\) be a root of maximal length. Call a simple root *met* if some
root of maximal length pairs nontrivially with its coroot. Some simple
coroot pairs nontrivially with \(a\), so some simple root is met. Suppose
that a long simple root \(i\) is not met. Indecomposability
(`FiniteCartanMatrix.indecomposable_exists_crossing`) gives adjacent
simple roots \(l\) and \(j\) with \(l\) not met and \(j\) met. Take a root
\(b\) of maximal length with \(\langle b,j^\vee\rangle\ne0\). Its
reflection \(s_j(b)\) also has maximal length. Both \(b\) and \(s_j(b)\)
pair trivially with \(l^\vee\), and
\(\langle s_j(b),l^\vee\rangle = \langle b,l^\vee\rangle -
\langle b,j^\vee\rangle\langle j,l^\vee\rangle\). This forces
\(\langle j,l^\vee\rangle = 0\), contradicting adjacency. So some root
\(b\) of maximal length has \(\langle b,i^\vee\rangle\ne0\). The long-root
criterion at \(i\) and the length equation give
\(\ell(b)\le\ell(i)\), so every long simple root has maximal length.
Next, along each edge \(j\)–\(l\) of the Cartan diagram, the equation
\(\langle j,l^\vee\rangle Q(j^\vee) = \langle l,j^\vee\rangle Q(l^\vee)\)
from the unit-pairing step and the length equation show that the weighted
value \(Q(j^\vee)\ell(j)\) is the same at both ends. Indecomposability
propagates the weighted value to all simple roots. Cancelling the common
maximal length gives one exponent \(N\) for all long simple roots.

**The normalized kernel homomorphism.** In `exists_normalized_kernelHom`,
`HasMatsumotoKernel` gives an equivalence \(e\) from \(A\) to the kernel
with \(e(c(a,b)) = d_i(a,b)\) at the long simple roots. Then
\(\varphi(x) = \mathrm{milnor}(e^{-1}(x))^N\) satisfies
\(\varphi(d_i(a,b)) = \{a,b\}^{Q(i^\vee)}\) there.
`map_defect_of_long_simple` extends this to every root.

**The symplectic quotient.** `SymplecticSteinbergK2.toMilnorK2` is
`SymplecticSteinbergK2.lift` of the Milnor symbol. The Milnor symbol is a
bilinear Steinberg symbol, so it satisfies Matsumoto's (S1)–(S3). The
cocycle identity (S1) and the normalization in (S2) follow from
bilinearity. Invariance under inverting both arguments follows from
bilinearity as well. Multiplication of the second argument by \(1-a\)
preserves the value by the Steinberg relation \(\{a,1-a\} = 1\), which
gives (S3).

## Sources

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), registered as
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
Lemma 5.4, printed p. 26 (PDF p. 27), compares Steinberg cocycles: (a)
for opposite roots, (b) along Weyl conjugation, and (c) through the
commutator
\(h_\alpha(s)h_\beta(t)h_\alpha(s)^{-1}h_\beta(t)^{-1} =
c_\beta(t,s^{\langle\beta,\alpha^\vee\rangle})^{-1}\). The last is the
formula of `commutator_torusWord_torusWord`. Proposition 5.5, printed
p. 26 (PDF p. 27), states (S1)–(S3). Lemma 5.6, printed p. 28 (PDF p. 29),
derives them from bilinearity and \(c(x,1-x) = 1\), as in
`SymplecticSteinbergK2.toMilnorK2`.

R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
`steinberg-2016-lectures-chevalley-groups`, SHA-256
`e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`.
Chapter 3, Lemma 19, printed p. 22 (PDF p. 35), defines \(w_\alpha(t)\)
and \(h_\alpha(t)\) as above. Chapter 6, Lemma 37, printed p. 44
(PDF p. 57), gives (c) the conjugation of torus words by Weyl words,
(d) \(h_\alpha(t)x_\beta(u)h_\alpha(t)^{-1} =
x_\beta(t^{\langle\beta,\alpha^\vee\rangle}u)\) and (f) the conjugation of
\(h_\beta(u)\) by \(h_\alpha(t)\). Steinberg writes
\(\langle\beta,\alpha\rangle\) for \(\langle\beta,\alpha^\vee\rangle\). Steinberg derives these from the
defining relations of the Steinberg group. The proofs here use instead the
universality of \(\pi\) and the Library's character action.

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by
\(K_2\)*, Publ. Math. IHÉS 94 (2001), registered as
`brylinski-deligne-2001-central-extensions`, SHA-256
`24ea359c677a6c767a5eeeffad7d39f7019d875d3f18c5280f5086414e182ba5`.
In 11.1 the group is \(\mathrm{SL}_2\) with root \(\alpha\).
(11.1.4)–(11.1.5), printed p. 73 (PDF p. 69), compute Steinberg's cocycle
on the torus for the extension by \(K_2\) defined by \(Q\):
\(c(\alpha^\vee(a),\alpha^\vee(b)) = Q(\alpha^\vee)\{a,b\}\), written
additively. The normalization
\(\varphi(d_\alpha(a,b)) = \{a,b\}^{Q(\alpha^\vee)}\) obtained here at
every root has this form on each rank-one subgroup.
