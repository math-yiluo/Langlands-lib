import Langlands.Endoscopy.Global.TransferSetup

/-! # Finite and adelic ordinary transfer for realized data -/

noncomputable section

open Langlands.Global Langlands.Stabilization.Geometric Langlands.RestrictedTensor
open scoped Classical

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {d : S.Datum}
  {Z : GlobalCentralTorus S.G} {R : Realization d} {ζ : Z.Character}

/-- Choices for a fixed realized datum. The local factors are specified in normalized
orbital coordinates. The exceptional set includes the ramified places. -/
structure TransferData (T : TransferSetup R ζ) where
  exceptional : Finset (Place F)
  good : T.GoodOutside exceptional
  ordinary : T.source.Source
  stable : T.target.Target
  sourceGood : ordinary.GoodOutside exceptional
  targetGood : stable.GoodOutside exceptional
  factors : ∀ v, (T.locus v).Factors
  classes : ∀ v q, (T.locus v).Classes q

variable {T : TransferSetup R ζ} (D : TransferData T)

namespace TransferData

abbrev matrix := T.matrix D.ordinary D.stable D.factors D.classes

abbrev stage {V : Finset (Place F)} (h : D.exceptional ⊆ V) : Index (blocks D.exceptional) :=
  ⟨blocks V, blocks_mono h⟩

/-- Analytic input for the graph theorem. -/
structure Hypotheses : Prop where
  transfer : D.matrix.LocalTransfer
  fundamentalLemma : D.matrix.FundamentalLemma D.exceptional

theorem inputs (H : D.Hypotheses) : D.matrix.family.Inputs (blocks D.exceptional) :=
  D.matrix.inputs D.sourceGood D.targetGood H.transfer H.fundamentalLemma

end TransferData

/-- Matching by all products of strongly regular rows at a finite set containing
the exceptional places. All orbital integrals use the specified quotient measures. -/
def IsTransferAt (D : TransferData T) (V : Finset (Place F))
    (f : T.source.At V) (g : T.target.At V) : Prop :=
  D.exceptional ⊆ V ∧ D.matrix.family.MatchesAt (blocks V) f g

/-- Adelic transfer by extension of finite matches and stable orbital equivalence. -/
def IsTransfer (D : TransferData T) (f : T.source.Test D.exceptional)
    (g : T.target.Test D.exceptional) : Prop := D.matrix.family.Matches f g

namespace TransferData

variable {V W : Finset (Place F)}

/-- Classical local matching on individual pure factors implies finite matching. -/
theorem pureAt (h : D.exceptional ⊆ V) {f : ∀ v, (T.source v).Test}
    {g : ∀ v, (T.target v).Test} (e : ∀ v ∈ V, D.matrix.LocalMatch v (f v) (g v)) :
    IsTransferAt D V (PlaceTests.pureAt V f) (PlaceTests.pureAt V g) :=
  ⟨h, D.matrix.matchesAt_pure (fun w => h (D.good.admissible.infinite_mem w)) e⟩

/-- Extension of a finite match by the two families of hyperspecial units. -/
theorem includeAt (h : D.exceptional ⊆ V) {f : T.source.At V} {g : T.target.At V}
    (e : IsTransferAt D V f g) :
    IsTransfer D (D.ordinary.family.includeAt (D.stage h) f)
      (D.stable.family.includeAt (D.stage h) g) :=
  D.matrix.family.matches_includeAt (V := D.stage h) e.2

theorem stage_surjective (U : Index (blocks D.exceptional)) :
    ∃ (V : Finset (Place F)) (h : D.exceptional ⊆ V), D.stage h = U := by
  let V := D.exceptional ∪ U.val.biUnion (fun i => match i with
    | none => (∅ : Finset (Place F))
    | some p => {Sum.inr p})
  refine ⟨V, Finset.subset_union_left, Subtype.ext ?_⟩
  change blocks V = U.val
  ext i
  cases i with
  | none => exact iff_of_true (none_mem_blocks V) (U.property (none_mem_blocks _))
  | some p =>
    rw [some_mem_blocks]
    constructor
    · intro hp
      rcases Finset.mem_union.mp hp with he | h
      · exact U.property ((some_mem_blocks _ _).mpr he)
      obtain ⟨_ | q, hq, h⟩ := Finset.mem_biUnion.mp h
      · contradiction
      · have : p = q := Sum.inr.inj (Finset.mem_singleton.mp h)
        exact this.symm ▸ hq
    · intro hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨some p, hp, Finset.mem_singleton_self _⟩)

/-- The direct-limit description can equivalently use ordinary finite sets of places. -/
theorem isTransfer_iff (f : T.source.Test D.exceptional) (g : T.target.Test D.exceptional) :
    IsTransfer D f g ↔ ∃ (V : Finset (Place F)) (h : D.exceptional ⊆ V)
      (x : T.source.At V) (y : T.target.At V),
      f = D.ordinary.family.includeAt (D.stage h) x ∧ IsTransferAt D V x y ∧
        D.stable.family.Equivalent g (D.stable.family.includeAt (D.stage h) y) := by
  constructor
  · rintro ⟨U, x, y, hx, e, hy⟩
    obtain ⟨V, h, rfl⟩ := D.stage_surjective U
    exact ⟨V, h, x, y, hx, ⟨h, e⟩, hy⟩
  · rintro ⟨V, h, x, y, hx, e, hy⟩
    exact ⟨D.stage h, x, y, hx, e.2, hy⟩

/-- The adelic transfer of a product is represented by the product of local transfers. -/
theorem pure (h : D.exceptional ⊆ V) {f : ∀ v, (T.source v).Test}
    {g : ∀ v, (T.target v).Test} (e : ∀ v ∈ V, D.matrix.LocalMatch v (f v) (g v)) :
    IsTransfer D (D.ordinary.family.includeAt (D.stage h) (PlaceTests.pureAt V f))
      (D.stable.family.includeAt (D.stage h) (PlaceTests.pureAt V g)) :=
  D.includeAt h (D.pureAt h e)

variable (H : D.Hypotheses)

/-- Transfer between the invariant and stable finite orbital quotients. -/
def transferAt (H : D.Hypotheses) (V : Finset (Place F)) :
    D.ordinary.family.AtQ (blocks V) →ₗ[ℂ] D.stable.family.AtQ (blocks V) :=
  (D.inputs H).transferAt (blocks V)

/-- The induced map between the adelic orbital quotients. -/
def transfer (H : D.Hypotheses) :
    D.ordinary.family.Q (blocks D.exceptional) →ₗ[ℂ] D.stable.family.Q (blocks D.exceptional) :=
  (D.inputs H).transfer

theorem graphAt (h : D.exceptional ⊆ V) (f : T.source.At V) (g : T.target.At V) :
    IsTransferAt D V f g ↔ D.stable.family.classAt (blocks V) g =
      D.transferAt H V (D.ordinary.family.classAt (blocks V) f) :=
  (and_iff_right h).trans ((D.inputs H).matchesAt_iff _ _ _)

theorem graph (f : T.source.Test D.exceptional) (g : T.target.Test D.exceptional) :
    IsTransfer D f g ↔ D.stable.family.classOf (blocks D.exceptional) g =
      D.transfer H (D.ordinary.family.classOf (blocks D.exceptional) f) :=
  (D.inputs H).matches_iff f g

include H

theorem existsAt (h : D.exceptional ⊆ V) (f : T.source.At V) :
    ∃ g, IsTransferAt D V f g := by
  obtain ⟨g, hg⟩ := (D.inputs H).exists_at (blocks V) f
  exact ⟨g, h, hg⟩

theorem exists_transfer (f : T.source.Test D.exceptional) : ∃ g, IsTransfer D f g :=
  (D.inputs H).exists_match f

/-- At a fixed stage the full stable orbital values characterize all matches. -/
theorem uniqueAt {f : T.source.At V} {g : T.target.At V} (e : IsTransferAt D V f g)
    (g' : T.target.At V) : IsTransferAt D V f g' ↔ ∀ j,
      D.stable.family.orbitalAt (blocks V) j g' = D.stable.family.orbitalAt (blocks V) j g := by
  rw [D.graphAt H e.1, ← (D.graphAt H e.1 _ _).mp e]
  exact D.stable.family.classAt_eq_iff (blocks V) g' g

/-- Adelic matches form precisely one stable orbital equivalence class. -/
theorem unique {f : T.source.Test D.exceptional} {g : T.target.Test D.exceptional}
    (e : IsTransfer D f g) (g' : T.target.Test D.exceptional) :
    IsTransfer D f g' ↔ D.stable.family.Equivalent g' g :=
  (D.inputs H).matches_iff_equivalent e g'

theorem congr_source {f f' : T.source.Test D.exceptional}
    (e : D.ordinary.family.Equivalent f f') (g : T.target.Test D.exceptional) :
    IsTransfer D f g ↔ IsTransfer D f' g := by
  rw [D.graph H, D.graph H, (D.ordinary.family.classOf_eq_iff _ _).mpr e]

/-- Extension to a larger finite set preserves matching. -/
theorem enlarge (h : D.exceptional ⊆ V) (h' : V ⊆ W) {f : T.source.At V} {g : T.target.At V}
    (e : IsTransferAt D V f g) : IsTransferAt D W
      (transition T.source.unit (show D.stage h ≤ D.stage (h.trans h') from blocks_mono h') f)
      (transition T.target.unit (show D.stage h ≤ D.stage (h.trans h') from blocks_mono h') g) :=
  ⟨h.trans h', (D.inputs H).matchesAt_transition (V := D.stage h) (W := D.stage (h.trans h'))
    (blocks_mono h') e.2⟩

/-- The induced linear map on the orbital quotients is forced by the relation. -/
theorem transfer_unique (L : D.ordinary.family.Q (blocks D.exceptional) →ₗ[ℂ]
    D.stable.family.Q (blocks D.exceptional)) (h : ∀ f g, IsTransfer D f g →
      D.stable.family.classOf (blocks D.exceptional) g =
        L (D.ordinary.family.classOf (blocks D.exceptional) f)) : L = D.transfer H :=
  (D.inputs H).unique_transfer L h

end TransferData
end Langlands.Endoscopy.Global
