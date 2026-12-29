# Spectral inputs at a simple site

`SimpleInputsStatement` extracts the comparisons used before the local packet
formulas in the discrete decomposition of Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). This intermediate statement comes from the Hecke
formulation of spectral stabilization and the ordinary model at the
origin. It is conditional on that formulation's analytic and local inputs.

At each admissible level of a simple site, both displays use pairs
$(\nu,\chi)$ of an infinitesimal character and an outside Hecke character.
The original display consists of the occurring pairs. The model takes their
union with all pairs at which the virtual spectral part is nonzero.
The fibres group these labels by the radius `imaginarySize ν` and the
transferred class of the associated spherical family. Different infinitesimal
characters can have the same radius.

The conclusion gives `Decomposition` for the original display, including
the orthogonal Hilbert sum and projection series, and identifies the two
closed subspaces `inside` for every linear parameter. Thus enlarging the
display has no effect on the actual selections inside the discrete part.

`AssemblyInputs` collects the following data for the enlarged display.

* The parameter classes are injective and every fibre at nonnegative
  radius outside the parameter image has empty isotypic selection. There
  is a spectral frame, and at each level the character and fullness
  conditions hold.
* The ordinary Levi model has subsingleton height space and gives the
  prescribed invariant form at every level and nonnegative radius.
* At every such radius the invariant form has the prescribed level and
  class expansions. The endoscopic system is admissible and realizes the
  class identity after grouping by the given transfer.

The hypotheses include principal matching and principal system statements,
constituent and realization results and laws, the twisted expansion, simple
sites with spectra, diagram inputs, lower rank hypotheses, frames and local
models. At a site satisfying `PrincipalPlaces`, a principal matching exists.
For **each** principal matching there are comparison rows and an inhabitant
of `AssemblyInputs`. At nonnegative radii the rows consist of the stable
row with coefficient one and the proper endoscopic rows from the spectra.
The statement leaves the rows at negative radii unspecified. It does not
identify the traces of the local packet representations or compute the
multiplicities.
