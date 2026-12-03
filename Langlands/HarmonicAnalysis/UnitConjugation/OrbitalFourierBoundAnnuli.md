# Extending weighted Fourier bounds from Cartan annuli

Fix the data for a regular orbital Fourier transform in a noncommutative
finite-dimensional semisimple algebra over a characteristic-zero
nonarchimedean local field. `OrbitalFourierBoundFromAnnuliStatement` assumes
that locally integrable Fourier densities of all regular orbital distributions
for these Fourier data have local essential discriminant-weighted bounds
outside the central nilpotent translates. It gives a density of the fixed
orbital Fourier transform with pointwise weighted bounds on each compact.

For a compact set of targets, `cartanAnnulusCover` gives a compact set of
annulus representatives. Choose a compact open test region containing
these representatives. `exists_scaled_orbital_fourier_expansion` gives a
finite expansion of the Fourier transforms of the normalized dilated orbital
distributions for tests supported in this region. The coefficients are
uniformly bounded for the nonzero dilations in the closed unit ball.
The scalar covariance of Fourier densities identifies
the normalized dilated density at \(Y\) with \(w(sX)\theta(sY)\), where
\(w=\sqrt{|\eta|}\) and \(X\) is the source.

Each of the finitely many densities in the expansion has an essential
bound near every annulus representative. Finite subcovers and a finite
intersection give an open neighborhood of the compact annulus set on
which these bounds hold. Density uniqueness on this open region transfers
the test expansion to almost-everywhere equality of densities. The triangle
inequality gives a uniform bound for all the normalized dilated densities.
Homogeneity of \(\eta\) yields \(w(sX)w(Y)=w(X)w(sY)\), and regularity of
\(X\) gives \(w(X)>0\). This transports the bound to the dilated
neighborhoods for the original density. The conjugation and central translation
identities transport it to the remaining open images. These images cover
the regular part of the target compact. Second countability supplies a
countable subcover of their union, so one essential bound holds on the compact
by conull regularity. A compact exhaustion then gives a representative with
pointwise bounds on all compacts.

The finite comparison and exchange of scalar dilations between source
and target implement the argument of Harish-Chandra, *Admissible invariant
distributions on reductive p-adic groups*, AMS, 1999, §7, Lemmas 7.9–7.11,
Corollary 7.12 and the concluding annulus argument, printed pp. 45–47.
