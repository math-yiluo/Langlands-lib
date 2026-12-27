# Central cocharacters and the norm correspondence

`Langlands.Endoscopy.MW.CentralNormStatement` gives the cocharacter
case of the central map in Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.7 (1), pp. 10–11, and its action
on the correspondence of I.1.8, pp. 11–12. This is the case used to vary
a matching pair for the relevance implication in I.3.3, p. 60.

Consider a Weyl-compatible norm chart $N$ in characteristic zero, with
map $\xi$ between the pinned tori. Over an algebraically closed field
every central cocharacter $\psi$ of the source factors through its
pinned torus by a cocharacter $\nu$, and $\xi\circ\nu$ has central
image in the target on every test scheme. This assertion only concerns
cocharacters. It makes no assertion about other components of the center.

Now let the groups and twists be defined over $F$ and the geometric
chart satisfy `LeviNorm.Descends`. For a central cocharacter defined over
$F$ and $t\in F^\times$, write $a=\psi(t)$. There exists a rational
target point $z$, central on geometric points, such that $a$ and $z$ over
$\bar F$ have torus coordinates $s$ and $\xi(s)$ respectively. Then for
all rational twisted points $\delta,p$ in the chosen charts,

$$
a p\in\operatorname{normFiber}_N(z\delta)
\quad\Longleftrightarrow\quad
p\in\operatorname{normFiber}_N(\delta).
$$

The hypotheses are expressed entirely in terms of the chart. In
particular the root comparison of I.1.6 is replaced here by the lifting
of target Weyl actions in `NormChart.WeylCompatibility`. Neither the
translation identity nor its descent requires strong regularity.
