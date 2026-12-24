# Simultaneous descent of opposite root coordinates

Work over a nonarchimedean local field $F$ with separable closure $K$. For a rational Lie point $z$, `RadicalDirection` requires that $f(t)$ belong to the geometric unipotent radical of a cocharacter and that
$$
  \operatorname{Ad}(f(t)^{-1})z=z+(td)x
$$
for all $t\in K$. Here $d\in F$ and $x$ is a geometric Lie vector. This condition describes the displacement in a single root direction. It is an input to the descent argument. In particular, if $rx$ is fixed by Galois, then for $t\in F$ the displacement of $f(rt)$ is fixed, giving `RadicalStep`.

`LinkedLines` encodes the normalization $[[x,y],x]=2x$ of opposite root vectors. Assume $x\ne 0$, both lines are Galois stable, and $x$ is primitive for a smooth integral model. If $2\ne 0$, `LinkedLines.normalize` produces a unit of valuation zero $s\in K^\times$ such that both $sx$ and $s^{-1}y$ are fixed. Indeed, `LocalModel.Primitive.exists_fixed` from `RootLineDescent` supplies $s$ for $x$. If $\sigma x=ax$ and $\sigma y=by$, applying the semilinear bracket map to the double bracket gives $a^2 b(2x)=a(2x)$. We can cancel $2x$ and $a$ since $\sigma(s)a=s\ne 0$. Thus $ab=1$, as required for the second normalization.

`scaleSL2` extends scalars on matrices and conjugates by $\operatorname{diag}(s,1)$. A check on entries gives a homomorphism, multiplying upper and lower coordinates by $s$ and $s^{-1}$ respectively and preserving diagonal matrices under extension. Given a geometric homomorphism on $\mathrm{SL}_2(K)$ with the two radical directions $(x,d)$ and $(y,-d)$, `LinkedLines.descend` uses this single change of coordinates. Provided the stabilizer of $z$ lies in both associated Levis, `GeometricLie.descend_root_hom` from `GeometricRadical` then gives a rational homomorphism on $\mathrm{SL}_2(F)$ with both radical inclusions and the specified geometric extension.
