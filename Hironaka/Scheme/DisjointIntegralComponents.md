# Schemes with disjoint integral components

Module `Hironaka.Scheme.DisjointIntegralComponents`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

The predicate `Scheme.HasDisjointIntegralComponents` requires the scheme to be reduced and any two irreducible components with nonempty intersection to coincide. The definition permits the empty scheme and imposes neither a common dimension nor a finiteness condition on the component set. For a scheme of finite type over a field this means a finite disjoint union of integral schemes, each component being open and closed; the file states only the definition and proves no lemma about it.

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Scheme/DisjointIntegralComponents.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
