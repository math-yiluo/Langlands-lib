/-
Copyright (c) 2026 Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Elliott (Resolution): formalization performed by Claude Fable 5.1

Copied from `Hironaka/Scheme/BlowUpSequence/Projective.lean` of github.com/resolutionorg/hironaka (commit
044d89c9455859446fc5e986667319f910e15f4b); the licence is in `licenses/Hironaka/LICENSE`.
Modified in Langlands-lib, 5 December 2026: the Lean options of the source's lakefile are set
after the imports; declarations whose names another part of the Library or one of its packages
also declares are renamed, as listed in `licenses/Hironaka/RENAMES.tsv.md`.
-/
module

public import Hironaka.Scheme.BlowUpSequence.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Hironaka.Scheme.BlowUpSequence.CompositeBlowUp
import Hironaka.Scheme.ProjectiveBundle.BlowUp

set_option autoImplicit false
set_option maxSynthPendingDepth 3

/-!
# The composite of a succession of blow-ups is projective

For a Noetherian scheme `X`, the composite `X_r → X` of a finite succession of blow-ups is a single
blow-up of `X` up to isomorphism (`AlgebraicGeometry.exists_blowUp_composite_iso`,
[Sta, Tag 080B]), and a blow-up of a locally Noetherian scheme is projective
(`AlgebraicGeometry.Scheme.IdealSheafData.isProjective_blowUpπ`, [Sta, Tag 02NS]); so the composite
is projective (`AlgebraicGeometry.Scheme.BlowUpSequence.isProjective_composite`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.BlowUpSequence

/-- **The composite of a finite succession of blow-ups of a Noetherian scheme is projective**: it
is a single blow-up up to isomorphism [Sta, Tag 080B], and blow-ups are projective
[Sta, Tag 02NS]. -/
theorem isProjective_composite {X : Scheme.{u}} [IsNoetherian X] (S : BlowUpSequence X) :
    HironakaIsProjective S.composite := by
  obtain ⟨K, -, e, he, -⟩ := exists_blowUp_composite_iso S
  rw [← he]
  have := K.isProjective_blowUpπ
  exact HironakaIsProjective.isIso_comp e.hom K.blowUpπ

end AlgebraicGeometry.Scheme.BlowUpSequence
