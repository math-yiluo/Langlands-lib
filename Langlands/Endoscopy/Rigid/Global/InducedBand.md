# Assembling a family of induced local band elements

Kaletha, *Global rigid inner forms*, §3.5, p. 37, combines the induced
localization maps on the local bands to obtain geometric adelic points of
the global band. `InducedBand` takes a continuous equivariant function
$x_v:\Gamma_F\to u_v(\overline{F_v})$ at every place. Equivariance means
$x_v(\operatorname{decomp}_v(d)t)=d\cdot x_v(t)$.

At index $i$ write $p_{v,i}(t)$ for the projection of
$\operatorname{loc}^P_v(x_v(t))$ to level $i$. To construct `point`, the
unit corresponding to a character $\phi$ must evaluate at $(v,t)$ to

$$p_{v,i}(t)(t\cdot\phi).$$

The character orbit map is locally constant since the open subgroup of
the level fixes every character. The level projection of the local point
is continuous with discrete target, hence this value is locally constant.
The character translation cancels the inverse translation in
`bandLocalization_smul_eval`, giving the equivariance required by
`GeometricAdeles.localUnit`.

Only the places of $i$ can contribute by `proj_bandLocalization_outside`.
Multiplying over those places yields `unit`, with the stated evaluations
even outside the product. Joint injectivity gives the character relations
and compatibility under changes of level, using equivariance of character
inflation. This constructs `assemble` in the inverse limit.

`coordinate` evaluates an adelic band point on $t^{-1}\cdot\phi$ at
$(v,t)$. Its value on `assemble` is thus simply $p_{v,i}(t)(\phi)$.
The coordinates distinguish points, and acting on a point by $\sigma$
replaces $t$ by $t\sigma$.

For a family parametrized by a space $X$, `continuous_assemble` assumes
joint continuity on $X\times\Gamma_F$ at each place. At a fixed level,
compactness of $\Gamma_F$ and the tube lemma give local constancy of each
projected family uniformly in $t$. Intersecting the neighborhoods for the
finitely many contributing places gives local constancy at that level,
which suffices for continuity into the inverse limit.
