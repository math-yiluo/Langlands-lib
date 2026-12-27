# Comparing rigid cocycles under a central projection

Use `IsCoverProjection K r f p j` from `CoverProjection`, a central map
$z:Z\to P$ and $t:Z\to G$ with $rz=t$. Assume $P$ is connected reductive.
The following two computations use the definition of `AbRelation` in
`Rigid.Abelianized`. Whenever the projection used to compare representatives
is surjective on $K$-points, lift a conjugating point to arrange equality of
representatives after projection. This preserves rigidity by centrality of
$z$ and local constancy of Galois orbits of points of $P$.

* `IsCoverProjection.ab_eq` assumes a canonical extension, surjectivity of
  $f$ on $K$-points and monicity of $fz$ on schemes. Two rigid classes for
  $z$ with the same image under $f$ project to equal abelianized classes for
  $t,p$. Choose representatives $a,b$ with $f(a)=f(b)$. Their restrictions
  to $u$ agree by monicity. Hence $b(w)a(w)^{-1}$ only depends on the image
  of $w$ in $\Gamma$, by centrality of the common restriction. A continuous
  section and the unique lift through $j$ give a locally constant cochain
  $y$ of $\Gamma$ in $A(K)$. The cocycle identities of $a,b$ give the
  twisted cocycle identity for $y$ after applying `conjugate_iff`. This is a
  witness of the relation on their projections.
* `IsCoverProjection.lift_relation` assumes surjectivity of $r$ on $K$-points.
  Given a witness $y$ of `AbRelation` from $u_1$ to $u_2$ downstairs and
  a lift of the first class, choose a representative $a$ mapping to $u_1$.
  Put $n(w)=j(y(\operatorname{proj} w))$. The lifted conjugation identity
  gives the cocycle law for $n a$ and forces $n(1)=1$. Thus $n a$ retains
  the restriction to $u$, is locally constant and projects to $u_2$.
  Since $f j$ is trivial on points the cocenter class is unchanged.
