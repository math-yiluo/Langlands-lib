# Whittaker heredity on the standard Levi unipotent

The proof of Theorem D.2.1 in AGIKMS uses heredity for normalized
parabolic induction. `StandardHeredityStatement` gives a geometric
step for this argument, with the subgroup in the inducing Levi fixed
by the original positive system.

Let \(G\) be connected reductive over a nonarchimedean local field,
\(i:T\hookrightarrow G\) a maximal split torus and \(\nu\) a generic
cocharacter of \(T\). Let \(\zeta\) pair nonnegatively with all simple
relative roots for \(\nu\). On rational points let \(U\) be the radical
for \(\nu\), and let \(P=MN\) be the parabolic for \(\zeta\), with the
projection and positive half modulus from `RationalWeyl.datum`.
Write \(V=U\cap M\) as a subgroup of \(M\) via `standardPart`.

1. There exists a rational normalizer point \(w\) satisfying `Aligned`.
   This means that \(-w^{-1}\zeta\) and \(\zeta\) are standard for two
   sets of simple roots and the Weyl action of \(w\) carries the first
   set onto the second.
2. Two characters of \(V\) agree if they agree on its elements lying
   in each indivisible positive root subgroup with root pairing zero
   against \(\zeta\). This is the test `RootAgreement`.
3. For every aligned \(w\), inverse conjugation gives a homomorphism
   \(r:V\to U\). For every character \(\chi:U\to\mathbb C^\times\)
   with open kernel and nontrivial restriction to each simple root
   subgroup, `InducedWhittaker.Cells` holds with Levi character
   \(\chi\circ r\).

The last conclusion specifies the character for the chosen lift. Comparing
it with a separately prescribed Levi character still requires the root test.
