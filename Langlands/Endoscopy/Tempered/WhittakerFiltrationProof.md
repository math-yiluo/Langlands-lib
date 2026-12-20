# Construction and stabilization of the compact characters

`Langlands.Endoscopy.Tempered.whittakerFiltration` proves
`WhittakerFiltrationStatement`; the page of that statement gives its
sources and explains its hypotheses. The module first builds, at one
level, the compact type of `Langlands.Endoscopy.Generic.CompactType` from
the data `WhittakerCoordinates`
(`Langlands.Endoscopy.Tempered.WhittakerCoordinates.compactType`), and
then applies two results of the Library along the filtration:
`Langlands.Endoscopy.Tempered.bracketPhase` (module
`Langlands.Endoscopy.Tempered.BracketPhaseProof`) and
`Langlands.Endoscopy.Generic.compactStability` (module
`Langlands.Endoscopy.Generic.CompactStabilityProof`).

The character at one level is the extension of S. Varma, *On a result
of Moeglin and Waldspurger in residual characteristic 2*, Lemma 6 (PDF
p. 10): the character on the positive factor is extended to the compact
group by declaring it trivial on the opposite factor. Varma passes to
the finite abelian quotient by the kernel of the character on a deeper
subgroup and shows that this quotient is the direct product of the
images of the two factors. The Lean proof computes directly with
commutators instead, and writes the positive factor first.

## One level: `WhittakerCoordinates.compactType`

Fix \(h\) : `WhittakerCoordinates U χ P K a e L M Z J b α`. The private
lemmas of the namespace `WhittakerCoordinates` take this hypothesis.

1. `coordinates`. Every \(g\in K\) equals \(ae(m)a^{-1}\) for some
   \(m\in L\): apply `image` to \(a^{-1}ga\).
2. `commutator`. Let \(g,k\in K\) and let \(up=gkg^{-1}k^{-1}\) with
   \(u\in U\cap K\) and \(p\in P\cap K\). Then \(\chi(u)=1\).
   Write \(g=ae(m)a^{-1}\) and \(k=ae(x)a^{-1}\) with \(m,x\in L\). By
   `half`, \(m=l+l\) with \(l\in M\), so \(m\in M\). Then `linearize`
   gives \(y,v\in L\) with \(e(y)=e(m)e(x)e(m)^{-1}\),
   \(e(v)=e(y)e(x)^{-1}\), \(v\in 2L+Z\) and \(v-b(m,x)\in J\).
   Since \(m\in L\subseteq L+Z\), `dual` gives \(\alpha(b(m,x))=1\),
   and `error` gives \(\alpha(v)=\alpha(b(m,x))=1\). As
   \(ae(v)a^{-1}=gkg^{-1}k^{-1}=up\), `deep` gives
   \(\chi(u)^{-1}=\alpha(v)=1\).
3. `character`. There is a homomorphism \(\eta:K\to\mathbb C^\times\)
   with \(\eta(k)=\chi(u)\) whenever \(k=up\), \(u\in U\cap K\),
   \(p\in P\cap K\). Choose by `factor` one such factorization
   \(k=u_kp_k\) of each \(k\) and put \(\eta(k)=\chi(u_k)\).
   - Independence: if \(k=up\) is another factorization, then
     \((u^{-1}u_k)(p_kp^{-1})=1\), which is the commutator of
     \(1\) with \(1\). Step 2 gives \(\chi(u^{-1}u_k)=1\).
   - Multiplicativity: for \(k=up\) and \(l=vr\) (the chosen
     factorizations) factor the commutator
     \(v^{-1}pvp^{-1}=wq\) of \(v^{-1}\) and \(p\) in \(K\). Then
     \(kl=(uvw)(qpr)\), step 2 gives \(\chi(w)=1\), and by independence
     \(\eta(kl)=\chi(u)\chi(v)\chi(w)=\eta(k)\eta(l)\). The value at the
     identity is \(\chi(1)=1\).
4. `compact_preimage` (for a topological group \(G\) and closed \(U,P\)).
   Let \(f:G\to\mathbb C\) satisfy \(f(up)=w(u)\) for \(u\in U\cap K\),
   \(p\in P\cap K\), with \(w\) locally constant on \(U\). For every set
   \(s\) of values, \(K\cap f^{-1}(s)\) is the image under
   multiplication of
   \((U\cap K\cap w^{-1}(s))\times(P\cap K)\). Both factors are compact:
   \(U\cap K\) and \(P\cap K\) are compact because \(U\) and \(P\) are
   closed and \(K\) is compact, and \(w^{-1}(s)\) is closed in \(U\)
   because \(w\) is locally constant. Multiplication is continuous, so
   \(K\cap f^{-1}(s)\) is compact.
5. `compactType` (for a Hausdorff topological group with a measurable
   structure and a measure \(\mu\), closed \(U,P\) and locally constant
   \(\chi\)). Put \(f(g)=\mu(K)^{-1}\eta(g)^{-1}\) on \(K\) and
   \(f=0\) off \(K\), so that \(f(up)=\mu(K)^{-1}\chi(u)^{-1}\).
   Local constancy: for a set \(s\) of values, the set
   \(K\cap f^{-1}(s^c)\) is compact by step 4, hence closed. If
   \(0\in s\) then \(f^{-1}(s)\) is its complement; otherwise
   \(f^{-1}(s)\) is the intersection of that complement with the open
   set \(K\). The support of \(f\) lies in the compact set \(K\). This
   gives a compact type \(C\) with \(C.K=K\) and character \(\eta\).
   `Factored` holds: the factorization is `factor`, and step 3 with the
   factorizations \(u=u\cdot1\) and \(p=1\cdot p\) gives
   \(\eta(u)=\chi(u)\) and \(\eta(p)=1\). Every field of `BracketChart`
   except `deep` is the field of the same name of \(h\). For `deep`,
   factor \(k=up\) and use \(\eta(k)=\chi(u)\) with the field `deep`
   of \(h\).

## Along the filtration: `whittakerFiltration`

At each level \(n\) in the eventual range of the last hypothesis, write
\(L_n=t_nL\) and take \(a,M,Z,J,b,q\) from that hypothesis.
`compactType` gives a compact type \(C\) with \(C.K=K_n\), `Factored`
and `BracketChart C a e L_n M Z J b α`, where \(\alpha\) is
`inversePhase ψ β x (t n)`. Two conclusions of `bracketPhase` are used.

- The first is `CommonPhase` for the conjugated test with the
  normalization \(\mu(K_n)^{-1}\alpha\). The volume hypothesis
  \(\mu(K_n)=\mathrm{vol}(L_n)\) turns this into the normalization of
  `WhittakerLattices`.
- The last, applied to the additive map \(q\), which preserves \(L_n\)
  and kills \(Z\), bounds the intertwining. Let
  \(u\in U\cap K_{n+1}\) intertwine the character of \(C\). The
  hypothesis gives \(m\in M\) with \(q(m)=m\) and \(u=ae(m)a^{-1}\), so
  \(u\in K_n\).

The private lemma `chooseEventually` turns the eventual existence of
these compact types into a single sequence \(C_n\): if they exist for
all \(n\ge N\), take at level \(n\) the one chosen for \(\max(N,n)\).
Eventually \(C_n.K=K_n\) and \(C_{n+1}.K=K_{n+1}\), so the
hypotheses on consecutive levels give
`(C n).Nested (C (n+1)) U P`. The private lemma `allNested` upgrades this
by induction to `(C n).Nested (C m) U P` for all \(m\ge n\), eventually.
The hypotheses of `compactStability` are now satisfied: elements of
\(U\) eventually lie in \(C_n.K\), the opposite factors eventually lie
in each open subgroup, and eventually the types are factored, nested
and have the intertwining bound. It gives `Approximates` and `Stable`
(its convolution scalar is not used). Together with the lattice
\(L\), the scalars \(t_n\), the hypotheses on \(L\), \(t_n\) and
`OrbitPatch`, and the phases above, these are the data of
`WhittakerLattices`.
