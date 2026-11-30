# Compatible candidates from simultaneous CM globalization

`Langlands.Henniart.certifiedCandidatePairGlobalizationTC` proves
`CertifiedCandidatePairGlobalizationTCStatement.{uK, uW, uV, uP}` for
independent universes of the local fields, Weil carriers, local automorphic
carriers, and global presentations. Given the seven inputs of the statement,
it constructs compatible Henniart candidates for any weak base change of a
prime cyclic step of p-adic fields certified by σ-lifts for every
\(\sigma \ne 1\), and any two group maps from the absolute Galois groups to
finite groups. The candidate domains cover their respective finite-factoring
spans, and compatibility holds on the span for the lower map.
[Target statement](HenniartCandidatePairGlobalizationTCStatement.md)

## The globalization

`certifiedCandidatePairCompatibility_of_globalInputs` first bounds the two
closed Weil factoring kernels by one finite Galois extension over the lower
local field. The fixed field of the pullback of its open normal fixing
subgroup is the bound over the upper field (`exists_upperBound`).
Simultaneous CM realization supplies an extension \(E/F\) of the same
prime degree, with a place \(v\) of \(F\) and a unique place \(w\) of \(E\)
over it. The completion identifications match \(F_v \to E_w\) with the
given local embedding. Realization supplies a family of paired-place
configurations at each base, indexed by subextensions of its local bound.
Both families are finite, so `towerFamilyGaloisOverfield` embeds their
inducing fields in one number field Galois over \(F\) and \(E\). The
relative Weil groups for both bases use the same arithmetic fundamental
class family.

## The two candidates and their comparison

Apply `relativePolePairing` with the certified pole comparisons at the
two distinguished places. This gives two positive isometries between the
generated Weil and automorphic images. Compose each with the completion
identifications and transport its automorphic carriers to `uV`. The
composite-map hypothesis supplies `LatticeMap.HenniartProperties` for
these maps.

For a Brauer generator at the lower field, exact-stabilizer character
realization and Harris's induction premise give a regular Hecke character
and a cuspidal weak induction. Local reciprocity identifies the prescribed
induced class with the exact class of the local monomial representation
after a modulus-one unramified twist. Constituentwise cyclic transfer
gives a finite family of associated pairs over \(E\). The associated
supercuspidal induction hypothesis supplies witnessed generators for the
lower pair and each member of the upper family. The relative Weil tower
comparison and the exact completion square identify the restriction of
the lower exact class with the sum of the upper classes. The nonsplit
strong support identity identifies the image under base change of the
lower support lattice element with the sum of the upper support elements.
Thus the sum of the upper witnesses gives membership in
`candidatePairCompatibleSubmodule` for the transported lower witness.
Uniqueness of σ-lifts gives unramified twist equivariance of the certified
base change. Together with the composite maps' twist properties, this
keeps the corrected generator in that submodule.
[Monomial comparison and the twist](HenniartCyclicComparisonAssemblyTC.md)

For the upper finite-factoring span, character realization at \(w\)
and the local induction formula put each upper Brauer generator in the
exact image of the upper domain by twisting a witnessed generator at \(w\).
`realizeExact_includeUnitary_mem_of_induced` extends both coverage
arguments to the respective spans. Injectivity of exact realization on
unitary lattices gives domain coverage, and
`isCandidatePairBaseChangeCompatible_of_exact_cover` yields the two
comparison identities on the lower span.

The final theorem supplies the bound, realization and local-to-relative
Weil tower hypotheses of `certifiedCandidatePairCompatibility_of_globalInputs`
using `exists_finiteGalois_pairedFactoring`,
`henniartCyclicCommonBaseRealization`, and `localRelativeWeilMapTower`.

## Mathematical origin

The proof uses the relative version of the character realization, Brauer
induction and composite-map construction in Henniart (2000), §§3.3–3.8
and §4.1. The cyclic comparison combines constituentwise monomial
transfer with the support form of strong lifting at \(v\).

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique* (2000), Théorème 2.4 and Corollaire, p. 445,
  Lemme 2.8, pp. 447–448, §§3.3–3.8, pp. 449–451, and §4.1, p. 452.
  `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  [Source record](../../notes/henniart/sources.md#h00)
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p* (1998), Proposition 4.8 and proof, pp. 201–203, and condition
  (4.12), p. 204. `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Source record](../../notes/henniart/sources.md#ha98)
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), Chapter III, Theorems 4.2 and 5.1,
  pp. 202–203 and 212–213. `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Strong support formulation](../Automorphic/Unramified/CyclicStrongBaseChangeSupportStatement.md)
- G. Henniart and B. Lemaire, *Changement de base et induction automorphe
  pour GL_n en caractéristique non nulle* (2011), II.2.9, Remarques (2)
  and (4), p. 70.
  `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
  SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.
  [Twist equivariance](HenniartCertifiedCyclicBaseChangeTwistEquivarianceProof.md)
