# Lifting a rigid cohomology class

`ReductiveObject.lift_pull` is a class-by-class lifting lemma for the proof of uniqueness in Kaletha §4.2. Work in characteristic zero with a separable closure \(K/F\), a canonical extension \(W\) and a valid object \([Z\to G]\) with fppf quotient \(q:G\to\bar G\). Each rigid class lifts to \([Z\to G\times_{\bar G}H]\) for some z-extension \(H\to\bar G\). The choice can depend on the class.

## The quotient cocycle

Take a representative \(c\) on \(W\). Its projection factors through the Galois group \(\Gamma\) by `quotient_cocycle_congr`. A continuous section supplied by canonicity shows that the resulting cocycle \(a\) is locally constant. Apply `zExtensionLift regularZExtension` to the class of \(a\) twice, using its conclusion for the first copy. This gives a z-extension \(p:H\to\bar G\) and a locally constant class above the given class.

`liftCocycle` adjusts a representative so that the projections agree pointwise. Lift the conjugating element along \(p\) on \(K\)-points, possible since \(K\) is algebraically closed. Conjugate the cocycle upstairs by the lift using the Galois action. Local constancy of the orbit map preserves local constancy of this new cocycle \(b\).

## Pairing on the pullback

`pair_rigid` forms the cocycle with components \(c(w)\) and \(b(\operatorname{proj}(w))\). The equality of their projections defines a point in the pullback. The two components jointly detect the cocycle law and local constancy.

For the algebraicity condition, `restriction_level` takes a finite level through which \(c|_u\) factors. Surjectivity of the level projection (`levelProjSurjectiveViaSepClosed`) shows that the level homomorphism takes values in the range of \(Z(K)\) everywhere. Injectivity of the inclusion identifies it with a homomorphism into \(Z(K)\). Composing with `pullZ` gives the required level homomorphism for the pair, since the inflated second component is trivial on \(u\). The first projection recovers \(c\) itself, so the resulting rigid class maps to the original one.
