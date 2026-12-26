# Constructing the projection on classes

For the framed presentation in the comparison with Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§4.9 and 5.6,
`Framing.Forgets` specifies how a homomorphism must act on all
families. The unframed bundle may be any one that becomes isomorphic
to the underlying torsor under `onFramedTest`.

Apply the inverse equivalence to the universal framed object's torsor
and take its point in the unframed model. This defines the underlying
morphism of `forget_hom`. Restricting along a classifying point
recovers the prescribed class by `restrictIso` and the universal
property of the framed bundle. The isomorphism can be lifted through
the full comparison functor. Compatibility with multiplication follows
by transporting a contracted product of unframed bundles and using
the induced map to the product of the framed objects.

`Forgets.compatible` chooses a preimage under the equivalence.
`Forgets.locallySurjective` first realizes an unframed class locally by
a bundle. The torsor over the mark is an fppf cover of the parameter.
Its tautological point supplies a frame after restriction to this cover.
The compatibility just proved identifies the image of the resulting
framed point with the required restriction of the class.
