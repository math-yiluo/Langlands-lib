# Lifting the difference under stable conjugation

In the comparison of torus measures through the derived cover in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§4.4 and 5.3, it is useful to identify the images of corresponding torus elements modulo the rational covering image. Here is the calculation for a shifted class and an upper transporter.

Let \(g\) carry the upper base point to a rational point. Let \(t\) be a rational adjoint lift in its base stabilizer. The commutator \(gtg^{-1}t^{-1}\) is rational. In fact \(g^{-1}\sigma(g)\) is in the stabilizer and commutes with \(t\) by the torus coordinates of `LieOrbitFactor`. The other difference \(t^{-1}\sigma(t)\) is central. Substituting these two identities proves Galois invariance in `stableCommutator`.

`AbelianLift.stableCommutator_image` computes its image using the central factor of the rational lift. For a rational element \(r\) of the lower stabilizer, `ShiftedClass.lift_mem_isotropy` verifies that its lift belongs to the upper stabilizer. Galois descent of the commutator then gives `ShiftedClass.stable_lift`. There is a rational point \(c\) of the covering Levi such that the stable conjugate of \(r\) by the image of \(g\) equals \(\pi(c)r\) on geometric points. In particular, the multiplier lifts over the original field.
