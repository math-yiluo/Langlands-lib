# Computing maps on the geometric point

`Langlands.Geometry.Perverse.weilPointSections` proves
`WeilPointSectionsStatement`. This is the point comparison for the
fixed-vector argument of BBD, *Faisceaux pervers*, §5.1.15.

On the geometric point the constant adic unit is projective. Indeed,
`bijective_globalSectionOfModHom` identifies maps out of the unit with
global sections. For an epimorphism of adic sheaves the underlying map
of sheaves induces a surjection on global sections here. Lifting the
section and using compatibility with composition gives a lift of the
original morphism.

For an exact functor $F$ of abelian categories and an object $P$ with
$FP$ projective, the derived image of $P[-i]$ is isomorphic to
$(FP)[-i]$. By `DerivedCategory.homSingleEquivOfProjective`, taking
degree $i$ cohomology gives a bijection on maps from this object.
Transport across the natural cohomology comparison for $F$ gives
$$
\operatorname{Hom}(DF(P[-i]),DF(K))
\simeq \operatorname{Hom}(FP,F\mathcal H^i K).
$$
The formula by composition preserves zero. Naturality identifies the
image of $DF(f)$ with $F$ applied to the map on cohomology, using the
canonical identification of $\mathcal H^i(P[-i])$ with $P$.

Apply this to the functor forgetting the Weil structure and the constant
Weil sheaf. The global section corresponding to the resulting sheaf map
is its value on $1$. For a Weil morphism, the map on sections commutes
with Frobenius and Frobenius fixes $1$, proving the fixed-section assertion.
