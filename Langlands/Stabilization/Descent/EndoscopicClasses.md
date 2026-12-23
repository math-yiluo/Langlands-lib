# Finiteness of the index set of the endoscopic union

`StableCorrespondence.EndoscopicClassesStatement` concerns two twisted
spaces $A,B$ in coordinates at rational origins over a number field $F$.
The source automorphism has finite geometric outer order, meaning that a
positive power becomes inner over $\bar F$. For a finite set $V$ of
places, take charts for the correspondence at each $v\in V$ and a
semisimple stable class $\mathcal O$ for $A$ over $F_V$. The set
`endoscopicClasses D O` of tuples of stable classes for $B$ corresponding
to $\mathcal O$ is finite. It can be empty. The points of these classes
form `endoscopicUnion D O`.

This is the finiteness assertion of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VI.5.1, p. 693, in the chart
formulation of `StableCorrespondence`. The statement allows arbitrary
finite $V$ and any local charts of the indicated type. The additional
global restrictions on $V$ and on the endoscopic datum in VI.5.1 are
unnecessary for this bound. The geometric parameter description on
pp. 692–693 controls the geometric classes. One must also account for
splitting into stable classes over each local field.
