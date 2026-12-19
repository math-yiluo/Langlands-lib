# Lifting a component class by Jordan decomposition

The theorem `semisimple` proves `SemisimpleStatement` of the module
`Langlands.Endoscopy.Generic.Semisimple` at all universe levels.

Choose a representative $x$ in the centralizer of the parameter by
surjectivity of the component presentation. The path of `Jordan.path`
from its semisimple endpoint to $x$ satisfies the equations of the dual
group, since all nonnegative powers of $x$ lie in the dual group.
Relative Zariski closedness therefore puts the entire path in the dual
group. Every parameter value commutes with $x$, so the path lies in the
parameter centralizer as well.

Translate the path on the right by $x^{-1}$. Its range is connected and
contains one. Thus the semisimple endpoint times $x^{-1}$ lies in the
identity component, which maps trivially to the component quotient by
the kernel formula. The semisimple endpoint represents the given class.
