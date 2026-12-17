# Change of group from a homogeneous space

Let $k$ be a commutative ring and $i:H\to G$ a homomorphism of affine,
flat, locally finitely presented group schemes over $k[[t]]$ that is a
monomorphism of schemes over the base. Let $Q$ be a homogeneous quotient
for $i$. Given `FppfTorsor.TwistedTorsorStatement` for the construction of
change of group, `mapGroupOfTwists_isClosedImmersionOnAffines_of_affine`
proves closed immersion on affine tests for affine $Q$, and
`mapGroupOfTwists_isImmersionOnAffines_of_quasiAffine` proves immersion
on affine tests for quasi-affine $Q$.

These are consequences of `Loop.MapGroupImmersion` and
`FppfTorsor.exists_orbit_quotient`. For a $k$-algebra $A$ and a framed
$G$-torsor on $\operatorname{Spec} A[[t]]$, pull $Q$ back to this disc.
The pullback maps to $Q$ by an affine morphism, since the map of discs is
a morphism between affine schemes. Hence the new quotient is quasi-affine
if $Q$ is, and affine if $Q$ is. Pullback preserves the monomorphism and
the required structure morphism properties. Applying the torsor quotient
theorem gives an orbit projection with the same affineness conclusions.
The two criteria in `Loop.MapGroupImmersion` apply to these projections
for all coefficient algebras and framed torsors.
