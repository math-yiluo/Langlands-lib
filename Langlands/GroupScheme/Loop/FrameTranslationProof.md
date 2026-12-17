# Loop translation of framed torsors: proof

`Langlands.GroupScheme.Loop.frameTranslation` proves
`FrameTranslationStatement`. The first part of the statement is assembled
from `translate_one`, `translate_mul` and `map_translate`, the second
from `translate_ofCoset`, and the third from the natural transformation
`translateNat`. Throughout, a loop $g\in G(A((t)))$ acts on a framed
torsor $(P,\alpha)$ by keeping $P$ and replacing the section $\alpha$
over the puncture by $g\cdot\alpha$, where $g$ is viewed as a section of
the group over the puncture through the inverse of `loopEquiv`.

## Action laws

`loopEquiv` is a multiplicative equivalence, so the identity loop gives
the identity section and the product $gh$ gives the product of the two
sections. On a representative of a class, `translate_one` and
`translate_mul` then follow from the identity and associativity laws of
the action of the group on sections of the torsor.

## Compatibility with extension of coefficients

Let $f\colon A\to B$ be a homomorphism of $k$-algebras, inducing the
morphisms `discSpecMap f` of discs and `puncturedSpecMap f` of punctured
discs. `Framed.map f` pulls the torsor back along the morphism of discs
and transports the action along `Descent.pullbackComparison`, the
isomorphism between the iterated base change of $G$ (first to the disc
over $A$, then along `discSpecMap f`) and its direct base change to the
disc over $B$. The extended loop `(loop G).map f g` is $g$ precomposed
with the morphism of punctured discs.

The private lemma `section_pullback` compares the sections attached to a
loop and to its extension, for any group scheme $H$ over a base $S$ and
any commuting square formed by maps $U\to D$, $U'\to D'$, $D'\to D$ and
$U'\to U$ over $S$. Take the section over $U'$ defined by the composite
$U'\to U\to H$, carry it to the iterated base change by the inverse of
the comparison isomorphism, and read the result as a point over $D$ by
`baseChangePointsEquiv`. The lemma says that this is the section over
$U$ defined by $U\to H$, precomposed with $U'\to U$. Both sides are
morphisms into a fibre product, so it suffices to compare their two
projections. The projection to $H$ is the composite $U'\to U\to H$ on
both sides, by `Descent.pullbackComparison_inv_fst` and
`sectionsEquiv_symm_fst`. The projection to $D$ is the structure
morphism on both sides.

`Framed.map_reframe` states that translating by $g$ and then extending
coefficients along $f$ agrees with extending coefficients and then
translating by the extended loop. Both framed torsors have the same
torsor, so only the frames need to be compared. `changeGroup_smul`
rewrites the action of a section $h$ on the transported torsor as the
action of $h$ composed with the inverse of the comparison isomorphism, a
section of the iterated base change. Then `FppfTorsor.pullbackPointsEquiv` identifies points of
the pulled-back torsor over the new puncture with points of the original
torsor over the new puncture viewed over the old disc. This
identification is injective and respects the action
(`FppfTorsor.pullbackPointsEquiv_smul`). By `map_frame_fst`, it sends
the pulled-back frame of any framed torsor to the old frame precomposed
with the morphism of punctured discs. By `section_pullback`, it sends the
section of the extended loop to the section of $g$ precomposed with the
same morphism. Precomposition commutes with the action
(`ModObj.comp_smul`), so both frames have the same image. On isomorphism
classes this is `map_translate`.

## Cosets

`ofCoset` sends the coset of a loop $h$ to the class of `ofLoop G h`, the
trivial torsor framed by the section of $h$. On the trivial torsor the
action is multiplication in the group, so translating by $g$ gives the
trivial torsor framed by the product of the sections of $g$ and $h$. This
is the section of $gh$ because `loopEquiv` is multiplicative, which gives
`translate_ofCoset`.

## The natural endomorphism

For a loop $g$ over $k$, `translateNat` translates at each $k$-algebra
$A$ by the image of $g$ under the structure map $k\to A$. For
$f\colon A\to B$ the structure map of $B$ is the composite of that of $A$
with $f$. Functoriality of `loop G` therefore identifies the image under
$f$ of the extended loop at $A$ with the extended loop at $B$, and
`map_translate` gives naturality. The component of `translateNat` at $A$
is translation by the extended loop by definition, which is the third
part of the statement.
