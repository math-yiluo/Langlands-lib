# Proof of the completed component comparison

`completedComponent` proves [the completed component
statement](CompletedComponent.md), which combines the torus quotient of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 3.9.4 (printed
p. 51), with the Lang argument in the setting of Lemma 8.2.4 (printed
p. 143).

The proof first uses `kottwitzPicard` for the bounded model's
relative identity component. This gives the isomorphism from its Picard
quotient to the geometric Kottwitz target, with its value on unramified
points and its Galois action.

`compare_inertia` identifies the subgroup defining that target with absolute
inertia. The kernel of restriction to the maximal unramified field is its
fixing subgroup, which is inertia. Transport of coinvariants along this
equality preserves every cocharacter representative. On these representatives
`inertiaGammaRepresentation_restrict` identifies the residual action with
`Local.inertiaCoinvariantAction`. Surjectivity of the projection to
coinvariants gives the identity on all classes.

`component_representative` compares the two lifts of an inertia-fixed point
used in the Kottwitz formula. They agree after extension to the separable
closure and therefore agree over the unramified field, by injectivity on
affine coordinates. Taking the class of the completed point and projecting
to the neutral model thus gives the class used in `kottwitzPicard`.

`assemble` composes the two isomorphisms with `neutralProjection`. The
representative comparison gives `IsKottwitzComponentMap`. Surjectivity and
compatibility with geometric Frobenius pass through the composition.
For the kernel, `model_lang` lifts a class to a group element $a$ integral
for the neutral model. For each $n>0$, `completedLang` supplies a neutral
integral element $b$ with $a\sigma^n(b)=b$. The group calculation in
`factor_lang` takes its class $d$ and uses compatibility with iterates to
obtain $d\,s^n(d)^{-1}=[a]$ in the original quotient. The class $d$ still
lies in the kernel since $b$ is neutral integral.
