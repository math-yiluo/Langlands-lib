# The common smooth compact carrier of normalized induction

`InducedFamilyCompactPicture` consists of the restrictions to `K̃` of the Library's
`ParabolicPair.inducedSmooth` at parameter zero. It has the topology transported by restriction
from the uniform norms on `K̃` of all iterated derivatives of the normalized sections in real Lie
algebra directions. Using the full induced sections gives the compact picture with smooth
coefficient vectors. For an infinite-dimensional inducing Hilbert space, the coefficient norms
include its Lie derivatives. In a local compact trivialization, the derivatives of a section
along `K̃` and the coefficient Lie derivatives give the compact Fréchet seminorms. The covariance
formula determines the remaining derivatives in the split and nilpotent directions. Restriction
is injective by `G̃ = K̃ M̃ Ã Ñ`.

`inducedFamilyCompactAction` acts by `v(k⁻¹ x)` on this space. `inducedFamilyKFinite` is the
submodule of vectors with finite-dimensional `K̃`-orbit span. `RealizesInducedFamilyVector` says
that a normalized smooth section at a specified parameter restricts to the given compact
function. The action at that parameter is read from the normalized section by translating before
restricting. `inducingCompact` is the subgroup `K̃ ∩ M̃` of `M̃`. `IsMinimalParabolicPair` uses
maximality of the abelian split part in the self-adjoint real Lie directions.

The compact model and its compact-finite subspace follow Bernstein–Krötz,
*Smooth Fréchet globalizations of Harish-Chandra modules*, arXiv:0812.1684v3, §11.3, printed
pp. 48–49, registered as `bernstein-kroetz-2014-smooth-frechet-globalizations-arxiv-v3`
(SHA-256 `f5f2e79d87532c9ac46389d7eb1606e0301eac0ba7c7972ab628e278e091ca3e`). The
right-covariant sections follow Knapp, *Representation Theory of Semisimple Groups* (1986),
§VII.1, (7.2), printed pp. 168–169, `knapp-1986-representation-theory-semisimple-groups`
(SHA-256 `a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`). The finite
cover and parabolic pair use Wallach, *Real Reductive Groups I* (1988), §2.1.1 and §2.2.1–2.2.7,
printed pp. 42, 48–51, `wallach-1988-real-reductive-groups-i`
(SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`).
