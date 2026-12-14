# Two rank-one changes of positive root

`Langlands.RealReductive.Sl2RootSwitchStatement L` records elementary identities for an $\mathfrak{sl}_2$ triple $(H,E,F)$ in a finite-dimensional complex Lie algebra. Set $x(s)=\exp(s\operatorname{ad} E)$ and $w=x(-1)\exp(\operatorname{ad} F)x(-1)$. For any $Y$ satisfying $[Y,E]=aE$ and $[Y,F]=-aF$ the asserted formulas are

$$
x(s)E=E,\qquad x(s)H=H-2sE,\qquad x(s)F=F+sH-s^2E,\qquad x(s)Y=Y-saE.
$$

Left multiplication by $x(-s)$ restores $F$ and $Y$ from $x(s)F$ and $x(s)Y$. For $s\ne0$ the other choice gives

$$
x(1/s)w x(s)F=s^2 F,\qquad x(1/s)w x(s)Y=Y+saF.
$$

These are internal adjoint calculations for changing the sign of a root. They allow the left multiplier to use $s$ for small parameters and $1/s$ for large ones. The formulas follow by truncating the exponential series on the displayed vectors using the bracket relations.
