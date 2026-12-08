# The compact restrictions of induced sections

For blocks `π` of a block shape `B` and a parameter `s`, a section `f` of the
normalized induced representation `I(π, s)` (`induced`) is determined by its
restriction to the maximal compact subgroup `K` (`compactRestriction`, injective by
`compactRestriction_injective`). The space of all functions `K → ⊗ π_i` is the compact
chart `CompactChart T B π`, which does not depend on `s`.

`chartRange T B π` is the subspace of the compact chart consisting of the compact
restrictions of sections. It is defined as the range of `compactRestriction` at the
parameter `0`. It does not depend on the parameter:

- `compactRestriction_mem_chartRange`: the compact restriction of a section of
  `I(π, s)` lies in `chartRange` for every `s`, because `extendParameter f 0` has the same
  compact restriction (`compactRestriction_extendParameter`);
- `exists_compactRestriction_eq`: conversely, every element of `chartRange` is the compact
  restriction of a section of `I(π, s)` for every `s`, again by `extendParameter`.

This is the Iwasawa decomposition `G = P K` in the form used throughout the
normalized-operator modules: restriction to `K` determines a section, and the compact
restriction of a section at one parameter is the compact restriction of exactly one section
at every other parameter. The module makes no claim about which functions on `K` are compact
restrictions of sections; `chartRange` is defined as the range of `compactRestriction`, not
described intrinsically.
