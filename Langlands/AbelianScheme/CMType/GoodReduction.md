# Potential good reduction with integral multiplication

`Langlands.AbelianScheme.CM.transport` conjugates an endomorphism by an
isomorphism of abelian schemes. Composition in the endomorphism ring is
written with the right factor applied first. Thus for an isomorphism
$e:A\simeq B$ and $a\in\operatorname{End}(A)$ the resulting endomorphism
$b$ of $B$ satisfies $b\circ e=e\circ a$. This construction and `liftAction`
allow one to carry an entire ring action through a generic identification.
The latter lemma lifts elements through an injective homomorphism when they
lie in its range. Injectivity gives the ring laws for the lifts.

`CM.goodReduction` applies these constructions to an abelian variety of
dimension $d$ over the fraction field of a DVR with an action of the ring
of integers of a number field $L$ of degree greater than $d$. It gives an
abelian scheme of relative dimension $d$ over an extension of DVRs with
finite fraction field extension and an integral action intertwining with
the given one on the generic fibre. This includes the degree $2d$ case
of `CMTypeIntegralModelStatement`.

Apply `potentialSemistableReduction` and take rational cocharacters of
the geometric special fibre of the resulting Néron model. Their dimension
is the torus rank by `SplitSemiabelianPresentation.finrank_rationalCocharacters`,
so `NeronModel.torusRank_le` bounds it by $d$. The generic action induces an
action of the ring of integers on this space by
`Shimura.HarrisTaylor.neronFibreCocharacterAction` after rationalizing the
endomorphisms. The integral basis spans $L$ over the rationals, so
`IntegralOrderExtension.extend` makes the space a vector space over $L$.
Any nonzero such space has rational dimension at least $[L:\mathbb Q]$.
Hence the torus rank is zero.

The geometric special identity component is therefore proper.
`abelianReduction` and `NeronModel.smoothOfRelativeDimension` give the
abelian scheme with its dimension. Restriction of its endomorphisms to the
generic fibre is injective by flatness and separatedness and surjective by
the Néron mapping property for group homomorphisms. Applying `liftAction`
to the transported action finishes the proof.
