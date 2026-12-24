# Derived dimension of a noncentral descendant

Arthur, *A stable trace formula II. Global descent*, §1, pp. 11–12,
uses a component of the preimage of the neutral centralizer in the
quotient by the prescribed central torus. The first alternative of the
induction on p. 15 asks for a strict decrease in the dimension of the
derived group. `DescendantDimensionStatement` formulates the algebraic
implication needed to apply this alternative in the rational sum.

Assume `RationalComponentRatioStatement`, in particular its equality
of the neutral centralizer upstairs with the preimage of the neutral
centralizer downstairs on every test scheme. Let $G,Q,H$ be global
reductive $K$-groups over a number field and $q:G\to Q$ a global
central extension. Choose components $i$ of $G$ and $l$ of $H$, and
a rational point $s$ of $G_i$. Suppose $H_l$ is identified by a
`GlobalDescendant` with the preimage in $G_i$ of the neutral centralizer
of $q_i(s)$, and $q_i(s)$ is noncentral as a section of the quotient
component. The conclusion is

$$
  \dim (H_a)_{\mathrm{der}} < \dim (G_b)_{\mathrm{der}}
  \qquad\text{for every component pair }a,b.
$$

Here `Component.derivedDimension` uses the Lie dimension of the actual
derived subgroup. These groups are smooth in characteristic zero.
The statement needs no separate semisimplicity assumption since the
reductive model of the preimage is itself a hypothesis.

The reason to expect strictness is that equality for the identified
components would force the image of $H_l$ to contain the derived group
of $G_i$. Then $s$ would commute with the derived group. The central
product decomposition of a connected reductive group would make $s$
central, and hence so would be its quotient image. The frame identifies
components geometrically, explaining the quantification over all pairs.
This file states the implication and does not prove it.
