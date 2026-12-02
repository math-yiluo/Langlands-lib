import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleSplit
import Langlands.Automorphic.ComplexPlaceParameterWeights

/-!
# An unlinked complex parameter is determined by its two exponent multisets

Statement only (no proof). A list of complex character data in which no two characters are
linked is determined up to order by the multiset of its `z` exponents together with the multiset
of its `z̄` exponents. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.LocalFactor.Archimedean

/-- **Recovery of an unlinked complex parameter from its exponents.** Let `ds` and `ds'` be lists
of complex character data, neither containing two linked characters. If the `z` exponents
`zExponent` of `ds` and of `ds'` agree up to order, and the `z̄` exponents `zBarExponent` agree up
to order, then `ds` and `ds'` agree up to order. -/
def ComplexUnlinkedParameterRecoveryStatement : Prop :=
  ∀ ds ds' : List ComplexCharacterData, IsComplexUnlinked ds → IsComplexUnlinked ds' →
    (ds.map ComplexCharacterData.zExponent).Perm (ds'.map ComplexCharacterData.zExponent) →
    (ds.map ComplexCharacterData.zBarExponent).Perm (ds'.map ComplexCharacterData.zBarExponent) →
    ds.Perm ds'

end Langlands.Archimedean
