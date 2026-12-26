# Grouping the infinite factors and checking the level

`jointTensor` proves `JointTensorStatement`, an auxiliary identity for
Arthur, *The Endoscopic Classification of Representations*, §3.5, p. 161,
before (3.5.9). It uses the symmetric representatives supplied by the
first part of `HeckeFamilyProductStatement` under `PlaceTestsStatement`.

The sum of the infinite places and the selected finite places maps
bijectively to the selected places. Reindex the product by this bijection.
Projection from the adelic point to a single infinite place factors through
the whole archimedean component. On the selected finite places the
extension by zero has exactly the prescribed values. These observations
identify the two functions once the infinite product is a joint test.

To prove membership, take the symmetric test supplied by the outside unit.
Its value at the identity is nonzero since the trivial central shift works
and the inverse character takes values in units. At every selected finite
place use the slice of this test through the identity, retaining the
original infinite inputs. Take a symmetric representative of the new
tensor and fix the whole finite component at the identity. The outside
shift predicate is then the one at the identity. The resulting joint slice
is the infinite product times the outside value and one copy of the
nonzero identity value per selected finite place. Cancel this scalar in
the span of joint slices.

Finally the original representative gives Hecke space membership. An
outside translation fixes the coordinates of the product. It also leaves
the set of admissible central shifts unchanged by subgroup cancellation
at every remaining place. For twisted right translation, first use
preservation of the outside subgroup and commute the inverse central
shift past the translating element. Equality of shift predicates preserves
the chosen inverse character value, including the case of no admissible
shift where both outside functions vanish.
