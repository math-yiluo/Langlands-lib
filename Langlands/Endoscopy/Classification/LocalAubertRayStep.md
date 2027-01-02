# Central translation and the invariant cuts

This is an internal reduction of the twisted GL comparison for AGIKMS, §5.4, Theorem 5.4.1. It organizes the ray construction for one reflection-stable cut at a time, including the possibility that its set of relevant orientations is empty.

`RayAlignment` records a Levi norm datum with forward matching, the simultaneous torus lifts of two central homomorphisms and a cocharacter defining the source Levi. It is independent of the exponent. `Compares` expresses the required implication between the two chambers on that torus. `centralRay` uses the identity projection of the ordinary matching datum and `CentralRay.ofLeviModels` to obtain the central translation under the geometric, measure and factor hypotheses, with the norm-line and measured-motion criteria as inputs.

`PrincipalData.RayStep` requires the ordinary reductive point models at the projected labels, one twisted ray and a family of ordinary rays, with pinned chambers and central translations at every positive exponent. Only relevant orientations need character values. In `of_raySteps`, the proof extends these values by one away from the relevant orientations and restricts to the eventually positive exponents. This supplies the matrix ray criterion.

To recover reductivity at every standard label, `project_standard` uses the label's own cut and orientation. When the projection merges flags in the split even case, standardness excludes a middle cut. The filter then leaves the cut unchanged and the orientation is necessarily the first. Consequently `ParameterCharts.Pinned.geometry_of_steps` derives principal geometry from the steps on the pinned comparison and the given ordered cut at zero. It does not assert existence of the steps.
