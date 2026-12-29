import Langlands.Stabilization.Geometric.RealizedTransfers
import Langlands.Stabilization.Geometric.TransferRowsProof

/-! # From matching products to all geometric tests -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {S : Setting F} {Z : GlobalCentralTorus S.G}
  {ζ : Z.Character} {V : Finset (Place F)} {T : GeometricTests ζ V}
  {D : DistributionBasis ζ V T} {c : ProperClass S V}

namespace RealizedTransfer

variable (A : RealizedTransfer D c)

theorem match_unique {f : T.space} {g g' : A.tests.space}
    (e : A.Match f g) (e' : A.Match f g') : g - g' ∈ A.basis.stablyNull := by
  obtain ⟨a, b, ha, hb, hg⟩ := e
  obtain ⟨a', b', ha', hb', hg'⟩ := e'
  have h : A.basis.stablyNull.mkQ (A.tgt b) = A.basis.stablyNull.mkQ (A.tgt b') :=
    A.compatible.eq_of_match (ha.trans ha'.symm) hb hb'
  apply (Submodule.Quotient.eq _).mp
  exact ((Submodule.Quotient.eq _).mpr hg).trans (h.trans ((Submodule.Quotient.eq _).mpr hg').symm)

theorem admissible_matches (H : A.data.Hypotheses) (h : A.AdmissibleLift H)
    (f : T.space) (hf : f ∈ T.adm) : ∃ g ∈ A.tests.adm, A.Match f g := by
  obtain ⟨a, ha, haf⟩ := h hf
  obtain ⟨g, hg, he⟩ := ha
  obtain ⟨b, hb⟩ := A.data.existsAt H A.good a
  refine ⟨g, hg, a, b, haf, hb, (Submodule.Quotient.eq _).mp ?_⟩
  exact he.trans (A.compatible.pull_match H hb)

/-- Evaluate a stable basis element on the transferred class of a lift. -/
private def pulled (H : A.data.Hypotheses) (d : ↥A.basis.Δ) : A.setup.source.At V →ₗ[ℂ] ℂ :=
  (A.basis.stablyNull.liftQ (A.basis.endoscopic d.val) d.property).comp (A.compatible.pull H)

private theorem pulled_apply (H : A.data.Hypotheses) (d : ↥A.basis.Δ)
    {a : A.setup.source.At V} {b : A.setup.target.At V} (e : IsTransferAt A.data V a b) :
    A.pulled H d a = A.basis.endoscopic d.val (A.tgt b) := by
  rw [pulled, LinearMap.comp_apply, A.compatible.pull_match H e]
  rfl

/-- Irrelevant pairs contribute the zero functional. -/
private def sourceForm (d : ↥A.basis.Δ) : T.space →ₗ[ℂ] ℂ :=
  match A.image d with
  | none => 0
  | some δ => D.endoscopic δ

private theorem pulled_eq (H : A.data.Hypotheses) (h : A.ProductRows) (d : ↥A.basis.Δ) :
    A.pulled H d = (A.sourceForm d).comp A.src := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  have hx : ∀ i : ↥(blocks V), ∃ y : A.setup.target.Local i,
      A.data.matrix.family.MatchesLocal i (x i) y :=
    fun i => (A.data.inputs H).existsMatches i (x i)
  choose y hy using hx
  have hxy : IsTransferAt A.data V (PiTensorProduct.tprod ℂ x) (PiTensorProduct.tprod ℂ y) :=
    ⟨A.good, A.data.matrix.family.matchesAt_tprod (x := x) (y := y) hy⟩
  change A.pulled H d (PiTensorProduct.tprod ℂ x) = A.sourceForm d (A.src (PiTensorProduct.tprod ℂ x))
  rw [A.pulled_apply H d hxy, h x y hy d, sourceForm]
  cases A.image d with
  | none => rfl
  | some δ => exact ((transferRows D).2.2.1 δ _).symm

theorem matches_basis (H : A.data.Hypotheses) (h : A.ProductRows)
    {f : T.space} {g : A.tests.space} (e : A.Match f g) (d : ↥A.basis.Δ) :
    A.basis.endoscopic d.val g =
      match A.image d with
      | none => 0
      | some δ => D.endoscopic δ f := by
  obtain ⟨a, b, rfl, hb, hg⟩ := e
  have hn : A.basis.endoscopic d.val (g - A.tgt b) = 0 := d.property hg
  rw [map_sub] at hn
  rw [sub_eq_zero.mp hn, ← A.pulled_apply H d hb, A.pulled_eq H h d, LinearMap.comp_apply,
    sourceForm]
  cases A.image d <;> rfl

end RealizedTransfer

/-- Simultaneous matching, weight normalization and choices outside the given set. -/
theorem realizedTransfers : RealizedTransfersStatement := by
  intro F _ _ S Z ζ V T D R hi h
  constructor
  · intro c
    obtain ⟨hs, hr, H, ha⟩ := h c
    refine ⟨⟨?_, (R.entry c).admissible_matches H ha⟩, ?_⟩
    · intro f
      obtain ⟨a, hfa⟩ := hs f
      obtain ⟨b, hb⟩ := (R.entry c).data.existsAt H (R.entry c).good a
      exact ⟨(R.entry c).tgt b, a, b, hfa, hb, by rw [sub_self]; exact Submodule.zero_mem _⟩
    · intro f g e d
      have hx := (R.entry c).matches_basis H hr e d
      cases him : (R.proper.aux c).image d <;>
        change (R.entry c).image d = _ at him <;> rw [him] at hx <;> exact hx
  · intro c
    exact ⟨(Setting.iota_eq hi (R.entry c).rep).symm,
      TransferSetup.GoodOutside.mono _ (R.entry c).data.good (R.entry c).good,
      fun _ _ _ => (R.entry c).match_unique⟩

end Langlands.Stabilization.Geometric
