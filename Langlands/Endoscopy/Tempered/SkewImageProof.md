# Lifting by induction on positive degrees

`Langlands.Endoscopy.Tempered.skewImage` proves
`Langlands.Endoscopy.Tempered.SkewImageStatement`. The notation follows
the statement: \(F\) is a field of characteristic zero, \(b,x,h\) are
square matrices over \(F\), \(b\) is invertible,
\(B(u,v)=u^t b v\), a matrix \(y\) is *skew* when \(y^t b+b y=0\),
\(h\) is skew, \(W_i\) is the eigenspace of \(h\) for the eigenvalue
\(i\in\mathbb Z\), and the \(W_i\) span the whole space. The proof is
elementary linear algebra: the module imports only the statement module
and Mathlib.

## Degrees

For a matrix \(z\), an integer \(d\) is a *degree* of \(z\) when
\(d=-(i+j)\) and \(B(u,zv)\ne0\) for some \(u\in W_i\) and \(v\in W_j\)
(`SkewImage.degrees`). The sign is chosen so that a matrix \(z\) with
\([h,z]=dz\) has no degree other than \(d\) (by the identity in
`SkewImage.smaller` below with \(a=d\)).

- *Finiteness* (`SkewImage.finite`). If \(d=-(i+j)\) is a degree, then
  \(W_i\) and \(W_j\) are nonzero, so \(i\) and \(j\) are eigenvalues of
  \(h\). An endomorphism of a finite-dimensional space has only finitely
  many eigenvalues, and \(\mathbb Z\to F\) is injective because \(F\)
  has characteristic zero. Hence the set of degrees is finite.
- *Positivity*. The hypothesis of the statement says that \(B(u,zv)=0\)
  whenever \(u\in W_i\), \(v\in W_j\) and \(i+j\ge0\). So every degree
  of such a \(z\) is positive.
- *No degrees means zero* (`SkewImage.zero`). If \(z\) has no degree, then
  \(B(u,zv)=0\) for all \(u\in W_i\), \(v\in W_j\). Since the \(W_i\)
  span, we get \(B(u,zv)=0\) for all \(u\) and \(v\). So
  \(b(zv)=0\) for every \(v\), and the invertibility of \(b\) gives
  \(z=0\).

## The operator that removes one degree

For \(a\in\mathbb Z\) put \(D_a z=hz-zh-az\) (`SkewImage.shift`).

- *Skewness* (`SkewImage.skew`). If \(h\) and \(z\) are skew, so is
  \(D_a z\). Substitute \(h^t b=-bh\) and \(z^t b=-bz\) into
  \((D_a z)^t b+b\,D_a z\) and simplify.
- *Degrees* (`SkewImage.smaller`). Let \(u\in W_i\) and \(v\in W_j\). The
  skewness of \(h\) gives \(u^t b h=-(hu)^t b=-i\,u^t b\), and
  \(hv=jv\). Hence
  \[
    B(u,(D_a z)v)=\bigl(-(i+j)-a\bigr)\,B(u,zv).
  \]
  So every degree of \(D_a z\) is a degree of \(z\) and differs from
  \(a\).

## Induction on a finite set of degrees

The lemma `SkewImage.lift` uses strong induction on a finite set
\(s\subset\mathbb Z\) of positive integers, ordered by strict inclusion.
It assumes the homogeneous lifting hypothesis of the statement. Its
claim is that every skew \(z\) whose degrees all lie in \(s\) equals
\([x,y]=xy-yx\) for some skew \(y\).

- *\(s\) empty.* Then \(z\) has no degree, so \(z=0=[x,0]\).
- *\(s=\{a\}\).* The degrees of \(D_a z\) lie in \(s\) and differ from
  \(a\), so \(D_a z\) has none. Hence \(D_a z=0\), that is,
  \([h,z]=az\) with \(a>0\). The homogeneous lifting hypothesis then
  gives a skew \(y\) with \([x,y]=z\).
- *\(s\) has two distinct members \(a\ne c\).* For \(e\in\{a,c\}\),
  \(D_e z\) is skew and its degrees lie in \(s\setminus\{e\}\), a
  proper subset. By induction there are skew \(y_a,y_c\) with
  \([x,y_a]=D_a z\) and \([x,y_c]=D_c z\). Since
  \(D_a z-D_c z=(c-a)z\) and \(c-a\ne0\) in \(F\), the skew matrix
  \(y=(c-a)^{-1}(y_a-y_c)\) satisfies \([x,y]=z\).

The theorem `skewImage` applies `SkewImage.lift` to the finite set of
degrees of \(z\). All of its members are positive by the positivity
remark above.
