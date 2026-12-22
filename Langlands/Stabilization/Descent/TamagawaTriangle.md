# Adelic classes and the degree-one cokernel

`Langlands.Stabilization.Descent.TamagawaTriangleStatement` is the
adelic exactness argument of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VII.7.14, pp. 910–911, through the
identification of \(D(I^\star,G)\) with a kernel before (2).

Use the Library's `TwistedElliptic.TorusResolution` for \(I\to G\).
In the application the tori \(T_{\rm sc},T,V\) correspond respectively
to \(S_{\rm sc},S,(1-\theta)(S)\) in the book. Write \(r:T_{\rm sc}\to T\)
for the covering map on tori and \(v:T\to V\) for the quotient. The first
torus `R.Ssc` of the stable resolution corresponds to \(\bar S_{\rm sc}\).
All complexes below use adelic points over the geometric adelic algebra
modulo diagonal geometric points, with continuous Galois cochains.

The map `R.shiftedInclusion` from the stable to the ambient resolution
is followed by the two maps
\[
 [T_{\rm sc}\xrightarrow{r}T]\xrightarrow{(1,v)}
 [T_{\rm sc}\xrightarrow{vr}V]\xrightarrow{(r,1)}
 [T\xrightarrow{v}V].
\]
Each pair occupies degrees \(-2,-1\). On p. 911 the last term of the
displayed exact sequence repeats the preceding term. The triangle on
p. 910 and the dual map (2) on p. 911 both require \(S\) in place of
\(S_{\rm sc}\) in this last term, as used here.

Assume the second cohomology vanishing for the first torus of the stable
resolution used on p. 910, and continuity of the ambient coefficient
actions for the discrete topologies. The statement asserts exactness on
total degree-zero classes at the first two displayed pairs. In particular
it gives an isomorphism from `R.DegreeOneCokernel` to the kernel at the
middle pair, induced by \((1,v)\). This formulation retains the full
stable resolution in the first map, incorporating the reduction to (1).
It does not require duality or assert the vanishing from ellipticity.
