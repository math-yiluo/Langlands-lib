# A kernel pair on a disc and its framed torsor

This is the local step in the proof of [PicardDiscAffine](PicardDiscAffine.md). Fix a formal disc $d$ on the geometric curve, an $\Omega$-algebra $A$, and a homomorphism $j:J\to H$ of commutative group schemes. Use the smoothness and affineness hypotheses of that statement. The individual lemmas only require the indicated parts of those hypotheses. Write $D=\operatorname{Spec} A[[T]]$ and $D^*=\operatorname{Spec} A((T))$.

`DiscPairs` uses the action obtained by first pulling back along the projection of the family and then along `d.familyMap A`. A pair consists of a torsor and a map to the pulled back $H$, equivariant for translation through the pulled back $j$ (`disc_smul`). The functor on objects `restrictDisc` restricts a global pair this way. The loop functor instead starts with the groups on the original formal disc and then changes coefficients. `groupComparison_naturality` and `comparison_map` compare the two homomorphisms of groups on $D$.

## From a pair to the local kernel

`PuncturedIso` says the underlying map of $j$ becomes invertible on $D^*$. By `isIso_orbit_puncture`, this makes the orbit map at the unit invertible there. The existence and uniqueness results of [KernelGluingFrame](KernelGluingFrame.md) give a section on $D^*$ sent to the unit. `frameHom` writes this section over $D$ and `frameHom_eq` characterizes it by the unit condition. Transporting the group action along the comparison isomorphism gives `discFramed`.

Under the corresponding comparison for $H$, the map of the pair gives `localAlong`, a map along the local homomorphism to the trivial $H$-torsor. It carries the frame to the unit frame. Thus it witnesses extension to the framed identity class, which proves `extendClass_discFramed`. For a global pair, `isDiscReduction_restrict` uses the identity on the underlying restricted torsor and checks the frame condition after projecting to the original $H$.

## Recovering the pair

Two equivariant maps $a_1,a_2$ from a torsor to the same translation space can be compared by $a_1^{-1}a_2$. Simple transitivity and equivariance make its two pullbacks to the torsor fibre product equal. `equivariant_ext` uses `CocycleTorsor.exists_desc` to descend this ratio to the base. Agreement on a section over a test that detects base sections forces the descended ratio to be the unit.

For $D^*\to D$, `unit_ext` supplies this detection property. The group comparison reduces the claim to injectivity of restriction from positive loops to loops of the affine local group of $H$, using `integrality` and `restrict_positive`. Consequently `discMap_ext` applies to the canonical frame. A framed isomorphism therefore respects the maps to $H$ after transport of the group action, giving `nonempty_iso_of_rel`.

Conversely, start with a framed torsor whose extended class is the identity. Choose a framed extension by `Framed.extends_exists` and use equality in the quotient to obtain a framed map from the extension to the trivial torsor. Composing gives a map along the local homomorphism. `pairOfAlong` transports this datum back to a pair on the disc. The original frame maps to the unit, so uniqueness of the canonical frame gives `exists_pair_of_extendClass`.
