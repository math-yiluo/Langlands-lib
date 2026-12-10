# Coordinates at a simple angular wall

`unitaryLieSimpleWall i k l` consists of the angles with
\(\theta_{i,k}=\theta_{i,l}\) and all other increasing pairs distinct
within each factor. For \(k<l\), the normal vector
`unitaryLieWallNormal i k l` has entries \(1,-1\) at the indicated pair
and zero elsewhere. Along that normal the repeated pair separates
by \(2t\). Each other difference remains nonzero near zero by
continuity and finiteness of the set of pairs.

Suppose the eigenvalue labels give the same equality relation as the
angles. The fiber of the label of \(k\) is then the pair \(\{k,l\}\).
The increasing enumeration from `UnitaryCentralizerBlocks` places these
in the first and second coordinates of the block. The projection of
the normal into every other block vanishes because neither of its two
nonzero coordinates belongs to that block.
