# The mass and local scalar at a rational lift

`descentMass` proves `DescentMassStatement` by combining the calculations
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.12–15, pp. 904–915. The proof uses the intermediate
statements and the data of `DescentMass.Inputs` at the chosen lift.

Fix \(d\in D\). This supplies nonemptiness whenever the argument uses
\(|D|\) as a denominator. Write \(m=m(d)\), let \(i_F,i_V\) be the
indices of `m.G` and `m.GV`, and let \(v\) be the covolume of `m.lattice`
for `m.μ`. For the character restriction \(r\) and local component
groups \(J_w\) in the inputs put
\[
 x=\frac{|\ker r|}{[B:\operatorname{im}r]},\qquad
 z=\left|\prod_{w\in V}J_w\right|,
\]
where \(B\) is the target of \(r\). Write \(d_R\) for the cokernel
order `R.d` of the torus resolution.

1. Apply `DescentMeasureStatement` to the lift set using the three maps
   whose joint image has index \(|Y.P|\). Replace the product of component
   orders by the order of their product. This gives
   \[
   |Y.P|/|D|=(\tau_I/\tau_G)\,d_R\,z.
   \]
2. In `connected`, apply `TamagawaComparisonStatement` to the fundamental
   domain and component fibres of `Comparison`. The component map at
   \(V\) has kernel `m.GV` and may have proper image. Keeping \(i_V\)
   and \(z\) distinct gives
   \[
   \tau_I=\tau(m)\,x\,i_F^{-1} i_V z^{-1}.
   \]
3. In `cokernel`, injectivity of the composite with \(r\) gives injectivity
   of `thetaRestriction`. Apply `TamagawaIntersectionStatement` to the
   exponential diagram. The positive component order gives finiteness
   of the component quotient, and the relative index is `splitDet` divided
   by this order. Evaluation on a finite integral basis embeds the real
   dual of `ambientX R` in a finite product of real lines. With this
   finite dimensionality, the relative index and the supplied duality,
   logarithm and lattice data, `TamagawaIndexStatement` gives
   \[
   d_R=x^{-1}\tau_G C^{-1}v^{-1}.
   \]

The finite kernel and cokernel of \(r\) give \(x\ne0\), the finite
product group gives \(z\ne0\), and \(\tau_G\ne0\) is assumed.
Substitution and cancellation of these three factors yield `Row.Ratio`,
\[
 \frac{|Y.P|}{|D|}= C^{-1}\tau(m)i_F^{-1}i_V v^{-1}.
\]
The display in VII.7.15, p. 915, prints \(C\) here. The inverse follows
from VII.7.14, p. 910, and agrees with the proposition in VII.7.10,
p. 900, and the corollary in VII.7.16, p. 916.

The given isomorphism carries the profile subgroup onto `m.GV` and
preserves its index, giving \(a=i_V^{-1}\) as in VII.5.9, p. 831,
and VII.8.1, p. 916. The left side of the ratio is nonzero since
\(Y.P\) is a finite group and \(D\) is finite and contains \(d\).
Thus \(\tau(m)\), \(i_V\) and \(C\) are nonzero. The nonzero natural
index gives `m.GV.FiniteIndex`. All conclusions are quantified over
lifts, so they also hold for empty \(D\).
