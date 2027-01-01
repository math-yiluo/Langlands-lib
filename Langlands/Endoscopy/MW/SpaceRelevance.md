# Testing relevance on the induced spaces

In Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue I*, I.1 and I.3.3–4, relevance of the smaller datum is tested
on its own rational correspondence. `SpaceRelevanceStatement` relates
the two forms of this test. At every fixed origin of an induced space,
the rational chart identifies `SpaceNorm.D` with `LeviNorm.D` and hence
preserves and reflects relevance. The former uses a regular centralizer
model and the latter uses commutativity of the geometric stabilizer.

For an embedding satisfying `LeviNorm.Correspondence` and a twist of
finite geometric outer order, the smaller space is relevant exactly when
`SpaceNorm.CommonPair` holds. This asks for one rational strongly regular
pair which remains a pair under both inclusions. It implies relevance of
the ambient space. The criterion includes empty fixed point sets. It
uses central variation from `LeviRelevance` to find a point in the common
strongly regular locus, since a given Levi pair may fail ambient strong
regularity.
