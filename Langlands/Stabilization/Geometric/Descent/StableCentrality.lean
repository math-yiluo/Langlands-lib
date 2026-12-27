import Langlands.Stabilization.Geometric.Descent.StableCentralFibre
import Langlands.Stabilization.Geometric.Descent.CentralLocalization
import Langlands.Stabilization.Geometric.Descent.SemisimpleBlocks
import Langlands.Stabilization.Geometric.Descent.DescendantDimension
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # Centrality on a stable part and strict descent in the stable sum -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent

section Field

variable {F : Type} [Field F] [CharZero F] {M : MultipleGroup F}
    {i j : M.Index} {x : (M.component i).points} {y : (M.component j).points}

/-- Centrality survives conjugacy across two different components of a frame.
Test centrality after faithfully flat extension, on arbitrary test schemes. -/
theorem CentralSection.of_geometric_conjugacy (hx : CentralSection x)
    (h : M.GeometricallyConjugate x y) : CentralSection y := by
  let a : barSpec F ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F))) := Over.homMk (barSpec F).hom
  have hfpqc := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Surjective a.left := hfpqc.1
  have : Flat a.left := hfpqc.2.1
  obtain ⟨f, hf, _⟩ := M.isClass
  have hc : IsConj (a ≫ x) ((f.ψ i j).toFun (𝟙 _) (a ≫ y)) := h f hf
  have he : (f.ψ i j).toFun (𝟙 _) (a ≫ y) = a ≫ x := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    have hz := (GroupScheme.center (M.component i).G).comp_mem a hx
    rw [← hg, ← (commute_of_mem_center hz g).eq, mul_inv_cancel_right]
  apply mem_center_of_flat_surjective a
  intro T b t
  apply (f.ψ i j).toFun (b ≫ 𝟙 _) |>.injective
  rw [map_mul, map_mul, (f.ψ i j).naturality, he]
  rw [← Category.assoc]
  exact (hx T (b ≫ a) _).eq

end Field

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.ΔE}
    {B : StableBase A e} {d : B.Fibre}

/-- A stable part containing a class which is central in the quotient. -/
def CentralPart (q : GlobalCentralExtension G Q) {χ : q.globalKernel.Character}
    (p : χ.Part S) : Prop := ∃ c ∈ p.val, (quotientClass q c).Central

theorem centralPart_iff {p : χ.Part S} {c : χ.SS S} (hc : c ∈ p.val) :
    CentralPart q p ↔ (quotientClass q c).Central := by
  refine ⟨?_, fun h => ⟨c, hc, h⟩⟩
  rintro ⟨b, hb, h⟩
  have hbc : c ∈ χ.stablePart S b := by
    rw [← GlobalCentralTorus.Character.blockOf_eq hb] at hc
    exact hc
  obtain ⟨x, y, hx, hy, he⟩ := hbc
  rw [← projectClass_eq q b x hx, central_projectClass_iff q rationalComponentRatio] at h
  rw [← projectClass_eq q c y hy, central_projectClass_iff q rationalComponentRatio]
  exact fun v => (h v).of_geometric_conjugacy (he v)

theorem central_extended_iff_part (e : A.ΔE) : CentralΔE q A e ↔ CentralPart q e.1 := by
  have hp (b : A.Γ) (hb : b ∈ (A.transfer e).support) : A.semisimple b ∈ e.1.val := by
    rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    exact A.liesOver ⟨e.1, i⟩
  constructor
  · intro h
    have hn : (A.A e.1).repr (A.B e.1 e.2) ≠ 0 :=
      (EmbeddingLike.map_ne_zero_iff).mpr ((A.B e.1).ne_zero e.2)
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
    have hm : (⟨e.1, i⟩ : A.Γ) ∈ (A.transfer e).support := by
      rw [DistributionBasis.transfer, Finsupp.support_embDomain]
      exact Finset.mem_map.mpr ⟨i, hi, rfl⟩
    exact ⟨_, hp _ hm, h _ hm⟩
  · exact fun h b hb => (centralPart_iff (hp b hb)).mp h

namespace StableBase

theorem central_iff (B : StableBase A e) : CentralΔE q A e ↔
    CentralPoint (G := Q) (S := S) ⟨Q.indices S (q.index B.i), B.x⟩ := by
  obtain ⟨c, hc, he⟩ := B.block
  have hy : (⟨G.indices S B.i, B.y.val⟩ : G.Points S) ∈ c.val := by
    rw [he]
    exact ⟨1, 1, by simp⟩
  rw [central_extended_iff_part, centralPart_iff hc, ← projectClass_eq q c _ hy,
    projectClass, LocalComponentClasses.central_mk_iff]
  exact Iff.of_eq (congrArg CentralPoint B.projects)

theorem Representative.central_iff (p : B.Representative d) :
    CentralSection p.image ↔ CentralΔE q A e := by
  rw [B.central_iff]
  have h (v : S) : CentralSection p.image ↔ CentralSection (B.x v) := by
    rw [← central_onPoints_iff ((Q.localization v.val).component (q.index B.i)) p.image]
    have he := (p.matchesAt.2 v).geometric
    let r := ((Q.localGroup v.val).component (Q.indices S (q.index B.i) v)).reductive
    change CentralSection (Q.rationalAt S (q.index B.i) p.image v) ↔ CentralSection (B.x v)
    constructor
    · intro hx
      exact hx.eq_of_geometric r he ▸ hx
    · intro hx
      exact hx.eq_of_geometric r he.symm ▸ hx
  refine ⟨fun hc v => (h v).mp hc, fun hc => ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
  exact (h ⟨_, T.arch v⟩).mpr (hc _)

variable {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved} {p : B.Representative d}

theorem Term.smaller_of_noncentral (Y : Term W p) (hdim : DescendantDimensionStatement.{0})
    (hn : ¬ CentralΔE q A e) : StrictlySmaller Y.H G :=
  hdim rationalComponentRatio F G Q Y.H q B.i p.s Y.l Y.E (mt p.central_iff.mp hn)

theorem Term.rank_lt (Y : Term W p) (hdim : DescendantDimensionStatement.{0})
    (hn : ¬ CentralΔE q A e) : inductionRank Y.H < inductionRank G :=
  InductionStep.rank_lt (.inl (Y.smaller_of_noncentral hdim hn))

end StableBase
end Langlands.Stabilization.Geometric.Descent
