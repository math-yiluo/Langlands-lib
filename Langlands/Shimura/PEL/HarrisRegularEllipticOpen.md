# The regular elliptic locus of the real Harris group

The real Harris group and its subgroup \(G_1=\{g:|\nu(g)|=1\}\) have open
regular elliptic loci. Regularity means that the placewise characteristic
polynomials have simple roots. Ellipticity means that the squared modulus of
each root equals the common similitude multiplier.

`isOpen_isRegularSemisimple` gives openness of the regular locus by taking the
finite intersection of the inverse images of the regular matrix loci. On that locus, ellipticity is
equivalent to the absence of an isotropic eigenvector at the distinguished
real place. A root whose squared modulus differs from the multiplier forces
its eigenvectors to be isotropic by the similitude equation, and such a root
must occur at the distinguished place if one exists at all. In the regular
elliptic case the signature-orthonormal eigenbasis identifies each eigenline
with a one-dimensional coordinate space on which the form is definite.

To see that admitting an isotropic eigenvector is a closed matrix condition,
normalize the vector to lie on the compact unit sphere. The condition that
\(T x\) is proportional to \(x\) on this sphere can be written
\(\langle x,x\rangle T x=\langle x,T x\rangle x\) using the positive definite
Hermitian form. Both this equation and isotropy for the signature form are
closed conditions in the matrix and vector variables. Projection along the
sphere is closed. Removing the resulting closed set from the regular locus
gives the assertion on the full real group, and restriction gives the
assertion on \(G_1\).
