# Existence of the data \(\tilde H_{*,\mathbb A}\) and \(\omega_*\)

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §II.1,
pp. 107–109) realize the sections \(\mathcal F_0(\omega)\) of the Eisenstein
series through the restricted product \(\tilde H_{*,\mathbb A}\) of local
maximal commutative subgroups \(\tilde H_{*,v}\) of the torus covers, and a
quasicharacter \(\omega_*\) of \(\tilde H_{*,\mathbb A}\) that extends \(\omega\)
and is trivial on the rational points. The module `KPStarCharacterExistence`
proves that such data exist, in the forms `IsKPLocalMaximalAbelianFamily` and
`IsKPStarCharacter` used by `KPFactorizableSectionsStatement`.

## Results

Characters of commutative groups:

- `complexUnitsDivisibleBy`: \(\mathbb C^\times\) is divisible; an \(n\)-th
  root of \(x\) is \(\exp(\log x/n)\).
- `exists_monoidHom_extension`: a homomorphism \(Q\to\mathbb C^\times\) from a
  subgroup \(Q\) of a commutative group \(G\) extends to \(G\). *Proof.* Baer's
  criterion for the divisible \(\mathbb Z\)-module \(\mathbb C^\times\)
  (`Module.Baer.of_divisible`, `Module.Baer.extension_property_addMonoidHom`),
  applied to the additive versions of the maps.
- `exists_monoidHom_extension_of_commute`: the same for a group whose
  multiplication is commutative but which carries no `CommGroup` instance (such
  as a commutative subgroup).

The local family:

- `exists_maximal_commutative_between`: a commutative subgroup \(B\) of a
  subgroup \(T\) lies in a subgroup of \(T\) that is maximal among the
  commutative subgroups of \(T\). *Proof.* Zorn's lemma
  (`zorn_le_nonempty₀`); the supremum of a chain of commutative subgroups is
  commutative because two elements lie in a common member of the chain.
- `liftedLevel_inf_kpLocalTorusPreimage_commute`: the lifted integral diagonal
  group (the intersection of the lifted level with the torus preimage) is
  commutative, since the lift of the level is a homomorphism and diagonal
  matrices commute.
- `exists_isKPLocalMaximalAbelianFamily`: every cover over the tame linear level
  has a family \(H\) as in `IsKPLocalMaximalAbelianFamily` with
  \(H_v\) containing the lifted integral diagonal group at every place. Apply
  the previous two items at each place; containing the lifted integral diagonal
  group at every place gives in particular the condition at almost all places.
- `kpPowerCenterPreimage_le_kpAdelicLocalProduct`: if
  \(M=\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\) (`kpPowerCenterPreimage`)
  commutes with the torus preimage \(\tilde H_{\mathbb A}\), it lies in the
  restricted product of every such family. *Proof.* Write \(m\in M\) as the
  image of a restricted family \(b\). At a place \(w\), the element \(b_w\) lies
  in the local torus preimage; for \(z\in H_w\), commuting \(m\) with \(j_w(z)\)
  and splitting \(m\) as an element commuting with the image of \(j_w\) times
  \(j_w(b_w)\) (`coverMap_eq_mul_localEmbedding`) gives
  \(j_w(z\,b_w)=j_w(b_w\,z)\), so \(b_w\) commutes with \(H_w\) and lies in
  \(H_w\) by maximality
  (`mem_of_commute_of_isKPLocalMaximalAbelianFamily`).

The character:

- `exists_isKPStarCharacter`: let \(M\) be central in \(\tilde H_{\mathbb A}\),
  \(\omega\) a character of \(M\), \(\omega_0\) its extension to
  \(S=H^*_k M\) (`kpRationalPowerCenterSubgroup`) trivial on the rational torus
  (`IsKPRationalExtension`), and \(H\) a family as above with
  \(M\le\tilde H_{*,\mathbb A}\). If some \(f\in\mathcal F_0(\omega)\)
  (`kpEisensteinSections`) has \(f(g_0)\ne0\), there is a continuous character
  \(\omega_*\) of \(\tilde H_{*,\mathbb A}\) extending \(\omega\) and trivial on
  the rational elements of \(\tilde H_{*,\mathbb A}\).

## Proof of `exists_isKPStarCharacter`

1. The function
   \(\varphi(u)=f(u g_0)\,\delta_B^{1/2}(u)^{-1}f(g_0)^{-1}\) on
   \(\tilde H_{\mathbb A}\) is continuous with \(\varphi(1)=1\), and on \(S\) it
   equals \(\omega_0\): an element of \(S\) is \(\sigma(t)\,m\) with \(t\) a
   rational diagonal matrix and \(m\in M\); the rational torus invariance and the
   \(M\)-law of \(f\) give \(f(\sigma(t)\,m\,g_0)=\omega(m)\,\delta_B^{1/2}(m)\,f(g_0)\),
   and \(\delta_B^{1/2}\) is trivial on the rational element
   (`borelHalfModulus_eq_one_of_map_eq_rational`).
2. `kpAdelicTorus_small`, applied to the neighbourhood
   \(\{\lvert\varphi-1\rvert<1/2\}\) of \(1\), gives a subgroup \(L\) of that
   neighbourhood, with trivial archimedean component, and a neighbourhood
   \(N_0\) of \(1\) whose elements are \(a\,l\) with \(a\in M\), \(l\in L\). For
   \(s\in S\cap L\), all powers \(\omega_0(s)^k=\varphi(s^k)\) lie within \(1/2\)
   of \(1\), so \(\omega_0(s)=1\) (`complex_eq_one_of_forall_norm_pow_sub_one_le`).
3. On the subgroup \(Q=\{s\,l: s\in S\cap\tilde H_{*,\mathbb A},\
   l\in L\cap\tilde H_{*,\mathbb A}\}\) of \(\tilde H_{*,\mathbb A}\) (a subgroup
   because \(\tilde H_{*,\mathbb A}\) is commutative), \(s\,l\mapsto\omega_0(s)\)
   is well defined by step 2 and a homomorphism; it extends to a character
   \(\omega_*\) of \(\tilde H_{*,\mathbb A}\) by
   `exists_monoidHom_extension_of_commute`.
4. \(\omega_*\) extends \(\omega\) (take \(l=1\)) and is trivial on rational
   elements \(\sigma(t)\) (they lie in \(S\), where \(\omega_0\) is trivial on
   them). For continuity at \(1\), given \(\varepsilon>0\) choose a
   neighbourhood \(V\) of \(1\) with \(V V^{-1}\) inside
   \(\{\lvert\varphi-1\rvert<\varepsilon\}\), and apply
   `kpAdelicTorus_small` to \(V\cap N_0\): an element \(h\) of
   \(\tilde H_{*,\mathbb A}\) close to \(1\) is \(a\,l'\) with \(a\in M\) and
   \(l'\in V\cap L\), so \(\omega_*(h)=\omega(a)=\varphi(a)=\varphi(h\,l'^{-1})\)
   lies within \(\varepsilon\) of \(1\). A homomorphism continuous at \(1\) is
   continuous (`continuous_of_continuousAt_one`).

## Sources and provenance

Kazhdan and Patterson choose \(\tilde H_{*,v}\), form
\(\tilde H_{*,\mathbb A}\) and take \(\omega_*\) in §II.1 (p. 107, with the
standard maximal abelian subgroup of p. 59 at almost all places, and
pp. 107–109 for \(\omega_*\)) without proving that the choices exist in this
generality; the statements of the existence results and their proofs here are
derived. Source: D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ.
Math. IHÉS 59 (1984), registered as `kazhdan-patterson-1984-metaplectic-forms`. The family is obtained by Zorn's lemma at each place, and the
character by continuity of \(\omega_0\), which is read off from a nonzero section
in \(\mathcal F_0(\omega)\), followed by extension through divisibility of
\(\mathbb C^\times\). When \(\mathcal F_0(\omega)=0\), no extension is needed
for the factorization statement, and the module assumes a nonzero section.
