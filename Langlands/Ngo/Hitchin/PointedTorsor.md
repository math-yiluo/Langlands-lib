# The pointed parameter space as a Weyl torsor

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), pp. 93–94, §5.3.1, chooses a point at infinity and a lift
of it to the cameral curve. The resulting pointed space lies over the
parameters that are regular semisimple at infinity.

In `Langlands.Ngo.Hitchin.PointedTorsorStatement`, $X$ is smooth over
$B$, $A$ is a scheme over $B$, and the mark $x:A\to X$ may vary. For
$a:A\times_B X\to C$ over $X$, let $U$ be `regularAt X rs a x`. On
$U$, `markedCharacteristic` evaluates $a$ along $x$. The scheme
`pointedBase` of lifts is defined by restricting the cameral cover to
this section of the curve family. `pointedToralIso` identifies it with
the pullback of $\pi:T\to C$ along the marked characteristic by pasting
the two pullback squares. The two descriptions agree over $U$.

Assume $\pi$ is finite and surjective, and étale over the specified
regular semisimple open. A finite étale group scheme $W/X$ acts on $T$
leaving $\pi$ invariant. `SimplyTransitiveOver` means that two points
of $T$ with equal image in the regular open differ by a unique group
element on the same test scheme over $X$. For the Weyl action this is
the torsor property of the toral morphism over the regular open.

`markedWeyl` pulls $W$ back along the mark restricted to $U$. For a
fixed rational mark it is the constant family over $U$ with group
scheme the fibre at the mark. `pointedAction` transports the action on
the pullback of the toral map through `pointedToralIso`.

The assertion is that the pointed scheme $P$ is finite étale and
surjective over $U$, with the shear map from the product of `markedWeyl`
and $P$ to $P\times_U P$ an isomorphism. This says that $P$ is a
torsor for the indicated group. `forgetToRegular` goes from $P$ to
the generically regular open and is étale. Its composite with the open
immersion is `forgetLift`, étale with image exactly $U$. The degree
bound in Lemma 5.3.2 pertains to the geometry of $P$ for the Hitchin
base and is unnecessary for these pullback assertions.
