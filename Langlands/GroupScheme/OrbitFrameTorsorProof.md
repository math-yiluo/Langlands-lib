# Construction of the frame bundle

`orbitFrameTorsor` proves `OrbitFrameTorsorStatement`, a step in the
description of the neutral gerbe in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §2.2, Proposition 2.2.1.

Form the equalizer of \(a,d:P\to Z\) in schemes over the base. Stability
of solutions lets the restricted action of \(H\) factor through the
equalizer. Its inclusion is monic, so the identity and multiplication
laws follow by composing with that inclusion. The same cancellation
transfers simple transitivity to points of the equalizer \(X\).

A solution on the fppf cover \(U\) lifts to \(s:U\to X\). The map
\((h,u)\mapsto (h\cdot s(u),u)\) identifies \(H\times_S U\) with
\(X\times_S U\). Indeed, on every test the second component of a
preimage is prescribed and simple transitivity determines the first.
`smooth_of_local_frame` descends smoothness of \(X\to S\) along \(U\to S\).
Surjectivity follows because the cover factors through \(X\). The
pointwise criterion for the torsor shear map now produces an fppf
torsor, and the universal property of the equalizer supplies its
frame bundle structure.
