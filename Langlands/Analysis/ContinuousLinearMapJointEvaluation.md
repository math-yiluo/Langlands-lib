# Joint evaluation of continuous linear forms

`jointEvaluation` takes continuous linear forms \(L_x\) on a
complex barrelled topological vector space, with \(x\) in a locally compact
parameter space. If \(x \mapsto L_x(v)\) is continuous for every \(v\), it
bundles the evaluation \((x,v) \mapsto L_x(v)\) as a continuous map.
The theorem `continuous_jointEvaluation` proves the continuity.

On a compact parameter neighborhood, the scalar image of each fixed vector
is compact. The Banach–Steinhaus theorem gives equicontinuity of the forms
on that neighborhood. At \((x_0,v_0)\), equicontinuity controls the change
from \(L_x(v_0)\) to \(L_x(v)\), and scalar continuity controls the change
from \(L_{x_0}(v_0)\) to \(L_x(v_0)\).
