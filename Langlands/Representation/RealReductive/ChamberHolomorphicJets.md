# Holomorphic continuation of the chamber jets

`complexLogarithmicChamber` allows complex central logarithmic coordinates
and requires strictly negative real parts in the simple-root logarithmic
coordinates. It is an open convex set whose real slice is the open chamber
in the coordinates of `ChamberLogarithmicSystem`.

`exists_holomorphic_chamberLogarithmicJets` gives a holomorphic solution of the
chamber system on this domain. Exponentiating the simple-root coordinates
maps the domain into the unit polydisc where the coefficient matrices of
`exists_chamberLogarithmicJetSystem` are holomorphic. The real jet equation
becomes the real-slice restriction of this complex system. The straight-path
extension theorem then gives the solution and its agreement with the real
jets throughout the open chamber.

This is the continuation step in the differential-system method of
Casselman and Miličić, *Asymptotic Behavior of Matrix Coefficients of
Admissible Representations*, §5 and Appendix A.1.
