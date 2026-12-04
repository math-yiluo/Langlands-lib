# Local acyclicity of the Fourier kernel at infinity

`Langlands.Henniart.Laumon.infiniteFourierChartAcyclicity` proves
`InfiniteFourierChartAcyclicityStatement` in `KernelAcyclicity`. It applies
`infiniteFourierChartAcyclicity_of_inputs` to the torsion acyclicity theorem
`infiniteFourierTorsionAcyclicity` and the lisse-locus vanishing theorem
`infiniteFourierLisseVanishing`. That reduction obtains the second assertion
from `isZero_infiniteFourierChartKernel_special`.

The first assertion is universal relative local acyclicity of the torsion
Artin–Schreier kernel extended by zero to `A × D'` over `D'`. The second is
vanishing of the special restriction of the extended kernel at `∞'`. The third
is vanishing of its vanishing cycles over every source open where the input
has lisse cohomology sheaves.

The sources are Katz–Laumon 1985, (2.4.1)–(2.4.4), pp. 372–376 of Publ. Math.
IHÉS 62, and Laumon 1987, Théorème (1.3.1.2), printed p. 146, and
Proposition (2.3.3.1)(i), printed p. 161.
