# Variations of the two frame sections and their stabilizer parameters

Work over a finite dimensional real normed algebra with involution $\tau$ and
fixed coefficient $a$. Given a continuous linear map $w$ into the skew
elements and a family $u$ of line isometries, the pivot, radical and line
isometries of `HermitianBallPivot` give two factorizations at the identity.

* `frameNullSection` uses a pivot with three free parameters. Its complementary
  factor `frameNullParameters` consists of a radical isometry and a line
  isometry and fixes $(0,1,0)$.
* `frameUnitSection` uses a pivot with one free off-diagonal entry, a radical
  isometry and a line isometry. The complementary `framePlaneParameters`
  consists of a pivot and a radical isometry which both fix $(1,0,0)$.

The four `hasFrameVariation` lemmas compute strict derivatives of evaluations
at zero. For example, on $(0,1,0)$ the null section has derivative
$(x,b,w(z))$ in the direction $(z,b,x)$. On $(1,0,0)$ the unit section has
derivative $(l(z),-\tau(p)a,-\tau(x)a)$ in direction $(z,p,x)$, provided
`IsFrameLineVariation` holds, meaning that $u(0)=1$ and the multiplier has
strict derivative $l$ at zero. The proofs precompose the elementary
variations with coordinate projections and add them using the product rule
at the identity from `HermitianFrameVariation`.
