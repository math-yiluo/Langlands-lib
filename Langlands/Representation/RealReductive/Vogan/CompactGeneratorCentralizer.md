# Centralizers of compact Lie algebra elements

The Levi factors of the compact gradings in Mœglin–Waldspurger I.7, printed pp. 626–627, are real centralizers. The compact generator \(Z\) is skew for the ambient involution, so the equations \(gZ=Zg\) are stable under that involution. Appending the scalar linear commutator equations to the ambient hull equations gives the real reductive structure on this subgroup.

An element of the ambient real Lie algebra belongs to the centralizer Lie algebra exactly when it commutes with \(Z\). Differentiating the exponential curve gives necessity, and commutation with every term of the exponential gives sufficiency. `compactGeneratorCentralizer` then uses base change to identify the complexified Lie algebra with the kernel of the adjoint action of \(1\otimes Z\).
