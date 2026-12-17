# Duality from the geometric component sequence

`Langlands.Ngo.Local.PicardComponentDualStatement` derives the duality
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.9,
Proposition 3.9.2, from the component sequence and the cameral
calculation of the centre. The inputs correspond to the descriptions
in §§3.9.3–7, pp. 50–53. The formulation separates the construction
of the geometric maps from the deduction of the two dual groups.

Let \(K\) be algebraically closed and \(L/K((t))\) a finite extension.
Use the branch and specialization in `CameralCentreFormula` and assume
that formula. Write \(Y\) for the cocharacter lattice, \(\pi:I\to W\)
for the inertia action and \(M=Y_I\). A homomorphism \(f\) on generic
fixed Weil points with values in \(M\) must satisfy `HasCameralClass`
at the chosen generic evaluation.

Consider group maps \(T\xrightarrow{\delta}H\xrightarrow{p}G\).
The groups \(H,G\) have separately continuous multiplication and \(p\)
is continuous. Write \(P_0=\pi_0 H\), \(P=\pi_0 G\) for the topological
component groups. Assume that the induced map \(g:P_0\to P\) is
surjective with kernel the image of \(T\to P_0\). In the Picard
application \(H,G\) correspond to \(J^0,J\), respectively. Assume
given an identification \(e:P_0\simeq M\) taking the boundary image
onto the classes under \(f\) of restrictions of integral central sections.

The kernel of \(g\) then corresponds under \(e\) to the kernel of
`coinvariantMap` from \(M\) to the auxiliary cocharacter coinvariants.
There is a torsion identification \(j\) satisfying `IsCameralPair`
with \(f\), for which the transported boundary image is precisely the
image of \(c=\)`centreToCoinvariants` on geometric centre components.
`RealizesPicardDual` gives the following conclusions for this \(j\).

* The sequence with first map \(e^{-1}c\) is exact at \(P_0\). There is
  a unique identification of \(P\) with \(N=\operatorname{im}
  (\text{coinvariantMap})\) carrying \(g\) to the projection \(q:M\to N\)
  via \(e\). In particular both component groups are small in the
  universe of the lattices, even when geometric points live in a
  larger universe.
* For the actual map \(Y\to M\to P_0\to P\), a character of \(Y\)
  over an algebraically closed field descends uniquely to \(P\) exactly
  when \(\pi(I)\) lies in the reflection subgroup `dualRootWeyl` of the
  character. Over \(\mathbb C\) the equivalent test is a unique
  factorization of \(\pi\) through the Weyl inclusion of the connected
  centralizer. This uses the inertia image as in the proof on p. 53,
  correcting the occurrence of the component group for \(J^0\) on p. 50.
* Over every base ring in the lattice universe, use \(M,N\) as the
  small models of the character groups. The duals of \(Y\to M\),
  \(q\), and their composite are closed immersions, compatible with
  composition. On arbitrary test schemes the first represents inertia
  invariants in the dual torus and the second represents the kernel
  of the dual of \(c\). Both descriptions include uniqueness of lifts.
