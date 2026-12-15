# Euclidean planes in the interval Gram expansion

`HeightIntervalChart.planeEntry` is the conjugated Weyl integral with Euclidean volume on the space of imaginary interval translations. The real parts are obtained by translating the interval strings by `x`. In `wallEntry_eq_planeEntry` the inverse unit-line coordinates recombine to give the imaginary variable, while the real displacement along the line translates the real centre.

`exists_planeEntry_scale` and `exists_centreEntry_scale` give both directions of the conversion between Euclidean volume and additive Haar measure in centre coordinates, including transport of kernel integrability. The inverse linear equivalence pushes Euclidean volume to a positive scalar multiple of additive Haar measure. This factor is real, so conjugation preserves it, and the same factor works for every Weyl test and kernel on the chart.

`planeEntry_zero_mem` applies `intervalGramSpan_of_weylIntegral` after this conversion. At zero real centre the block parameters agree with the centred chart parameters. An integrable kernel therefore gives an element of the interval Gram span provided the required proposition holds when the chart has one interval.
