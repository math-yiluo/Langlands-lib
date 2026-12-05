# The cuspidal fibre on a common spherical tail

Henniart and Herb, *Automorphic Induction for GL(n) (over Local
Nonarchimedean Fields)* (1995), Lemma 8.11, printed pp. 177–178, identify
the cuspidal classes in a restricted spherical trace fibre with the
Galois conjugates of the reference. Here a family of cuspidal spectral
presentations over a finite Galois extension is supplied together with
a common cofinite set of base places where all the induced Euler
polynomials are defined. The fibre consists of the indices whose
polynomials agree with the reference at every place in that set.

Pointwise equality on the common tail implies cofinite equality, so
`inducedEulerCuspidalFiber` gives a conjugating automorphism. Conversely,
`inducedEulerGaloisInvariance` gives equality at every tested place.
When the classes of the indexed presentations are distinct, the map
sending an index to its class embeds the fibre into the finite image of
the map sending each automorphism to the corresponding conjugate.
