# Finite étale level maps of the integral Harris moduli schemes

The finite étale cover of refinements of a fixed coarse tuple gives fine isomorphism classes by sending a lift to its compatible level structure on each connected component. Every fine class above the coarse class is obtained in this way. A representative on a connected component admits an isomorphism at the coarse level, and this isomorphism transports the fine level to a refinement of the fixed tuple. The componentwise lifts assemble because connected components are open on locally Noetherian schemes.

The resulting comparison with the class functor is natural in the test scheme. The proof uses the Tate comparison for successive base change and the matching comparison for finite étale fibre points.

Let \(B\) be the pullback of the Yoneda level map to a connected component \(S\) of the coarse representing scheme. Choose a representative of its universal coarse class, and let \(Z\to S\) be the finite étale refinement cover of that tuple. The representing isomorphisms induce a map \(q\colon Z\to B\). Applied to the class of \(B\to \mathcal S_U\), the surjectivity on lifts gives a section \(i\colon B\to Z\) of \(q\) over \(S\).

The composite \(Z\to B\to S\) makes \(q\) separated, locally of finite type and formally unramified. Since \(i\) is a section of \(q\), it is a closed immersion and étale. Its composite with \(Z\to S\) is \(B\to S\), which is therefore finite and étale. These properties are local on the target, whose connected components form an open cover.

`integralLevelFunctorConjugationIso` gives the natural isomorphism for translation to a conjugate level. Its inverse is induced by translation by the inverse element. The finite étale theorem applies to all transporter arrows between the supplied representing schemes, using only the representing isomorphisms. [Kottwitz, *Points on some Shimura varieties over finite fields*, §6, p. 392](https://doi.org/10.1090/S0894-0347-1992-1124982-1)
