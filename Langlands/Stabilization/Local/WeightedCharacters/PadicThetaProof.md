# Proof of the p-adic compact theta comparison on matching rows

`padicTheta` proves `PadicThetaStatement`, the application of
Mœglin–Waldspurger, vol. II, VIII.3.4–5 and VIII.4.3 to the geometric
hypothesis at the start of X.4.5(i), p. 1196.

1. `slice_eval` takes a representative of the almost compact class. At
   the height of the orbital index, evaluating the compact slice is the
   definition of the almost compact orbital form. At another height the
   point cutoff fixes the slice, whereas its scalar on the orbital form
   is zero by `OrbitalChart.atHeight`.
2. `transfer_slice` applies `Matching.IsTransfer.eval_apply` to the
   compact component. Every index in the support of the row has the
   height of the stable index by `TransferChart.height`. Thus the factor
   contributed by the cutoff is common to all terms.
3. `PadicInterval.stabilized` transports the geometric hypothesis to the
   link pair by the two endpoint identities. The given comparison of
   VIII.4.3 applied to the support, descent and elliptic data now identifies
   the endoscopic and ordinary theta maps at the bottom of this interval.
4. `PadicInterval.matches_of_theta_eq` evaluates the first endoscopic map
   at the height of a regular stable index. The realization equation of
   VIII.3.4 expresses that entry as the transfer of the endoscopic theta
   map on the ordinary group. Replace this map by ordinary theta and apply
   `transfer_slice`. The cutoff is one. Reindex the finite coefficient
   sum along the equivalence of orbital indices and use preservation of
   the orbital values. This gives the required matching equation for
   each translate. Stable determination is the other part of `Matches`.
