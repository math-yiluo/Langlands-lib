# The finite cone of split nilpotent orbital distributions

`Langlands.Endoscopy.SplitBC.splitNilCone` proves `SplitNilConeStatement` by supplying the two lower-orbit inputs to `splitFiniteCone`.

First apply `NilCone.lower_finite` to `splitNilFinite`, restricting the finite set of all nilpotent orbits to the ones of lower index. Next, for each lower element $z$ in defining dimension $d$, the condition $z^{d-1}=0$ witnesses nilpotence. Apply `splitNilConvergence` with the given group Haar measure to obtain the requisite quotient orbital distribution. The construction keeps the specified principal element and all three measures for its integral.
