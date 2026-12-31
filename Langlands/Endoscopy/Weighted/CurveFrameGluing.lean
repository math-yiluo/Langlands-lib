import Langlands.Endoscopy.Weighted.CurveFramePuncture
import Langlands.GroupScheme.TorsorModificationProof

/-! # Gluing torsors from restricted families of transitions -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted
namespace FrameDiagram

variable {Y : Scheme.{u}} {ι₀ : Type v} (L : FrameDiagram Y ι₀) (H : GroupScheme Y)

/-- Transitions extending to the discs almost everywhere. -/
def adelic : Subgroup (L.Loops H) where
  carrier := {a | ∀ᶠ i in cofinite, ∃ d : L.disc i ⟶ H.X, L.incl i ≫ d = a i}
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    exact Eventually.of_forall fun i => ⟨1, MonObj.comp_one _⟩
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    filter_upwards [ha,hb] with i h g
    obtain ⟨d,hd⟩ := h
    obtain ⟨e,he⟩ := g
    exact ⟨d * e, by rw [MonObj.comp_mul, hd, he]; rfl⟩
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    filter_upwards [ha] with i h
    obtain ⟨d,hd⟩ := h
    exact ⟨d⁻¹, by rw [GrpObj.comp_inv, hd]; rfl⟩

/-- Gluing on one Cartier patch with the transition taking the disc frame to
 the frame on the open. -/
theorem glue_patch [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    {U D K : Over Y} {i : K ⟶ U} {j : K ⟶ D} {I : Y.IdealSheafData}
    (h : IsCartierPatch I i j) (a : K ⟶ H.X) :
    ∃ (F : FppfTorsor H) (p : U ⟶ F.X) (q : D ⟶ F.X), a • (j ≫ q) = i ≫ p := by
  have := cartierPatchingStatement H I i j h
  obtain ⟨F,p,q,e⟩ := Modification.exists_modification i j a⁻¹
  exact ⟨F,p,q,by rw [e,smul_inv_smul]⟩
end FrameDiagram

namespace CurveFrame
open FrameDiagram

variable {k : Type u} [Field k] [PerfectField k] (X : Over (Spec (CommRingCat.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- The frame diagram using all canonical puncture maps. -/
abbrev frames := diagram X δ (branch X δ)

variable {H : GroupScheme (geom X)} [IsAffineHom H.X.hom] [Flat H.X.hom]
  [LocallyOfFinitePresentation H.X.hom]
  (a : ∀ x : Places X, punct X δ x ⟶ H.X)

/-- Glue over the selected places and obtain the prescribed sections there. -/
theorem glue_marked (s : Finset X.left) (hs : ∀ t : s, IsClosed ({t.val} : Set X.left)) :
    ∃ (F : FppfTorsor H) (p : away X (coeffs k) s hs ⟶ F.X),
      ∀ x : Places X, x.val ∈ s → ∃ q : disc X δ x ⟶ F.X,
        a x • (incl X δ x ≫ q) = branch X δ x ≫ genericOpen X s hs ≫ p := by
  let v : s → Places X := fun t => ⟨t.val,hs t⟩
  let d : ∀ t : s, Coordinate X t.val := fun t => δ (v t)
  let i := intoAway X s hs d (coeffs k) cartierDiagramStatement
  let j := intoDiscs X (coeffs k) s d
  let g : punctures X (coeffs k) s d ⟶ H.X :=
    Over.homMk (Sigma.desc (fun t : s => (a (v t)).left)) (by
      apply Sigma.hom_ext
      intro t
      rw [Sigma.ι_comp_desc_assoc]
      exact (Over.w (a (v t))).trans (Over.w (punctureι X (coeffs k) s d t)).symm)
  have h := isCartierPatch X s hs d cartierDiagramStatement (coeffs k)
  obtain ⟨F,p,q,hq⟩ := glue_patch H h g
  refine ⟨F,p,fun x hx => ?_⟩
  let t : s := ⟨x.val,hx⟩
  let l := punctureι X (coeffs k) s d t
  have : IsOpenImmersion (away X (coeffs k) s hs).hom := h.openImmersion
  have hi : l ≫ i = branch X δ x ≫ genericOpen X s hs := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (away X (coeffs k) s hs).hom).mp
    rw [Over.w,Over.w]
  have hg : l ≫ g = a x := Over.OverMorphism.ext (Sigma.ι_comp_desc _ _)
  have hj : l ≫ j = incl X δ x ≫ discι X (coeffs k) s d t := puncture_square X (coeffs k) s d t
  have e : l ≫ (g • (j ≫ q)) = l ≫ i ≫ p := congrArg (l ≫ ·) hq
  rw [ModObj.comp_smul,hg,← Category.assoc,hj,Category.assoc,← Category.assoc l i,
    hi,Category.assoc] at e
  exact ⟨discι X (coeffs k) s d t ≫ q,e⟩

/-- Every adelic tuple is realized by an actual torsor. -/
theorem glue (ha : a ∈ (frames X δ).adelic H) : ∃ F : FppfTorsor H, Realizes (L := frames X δ) a F := by
  change ∀ᶠ x in cofinite, ∃ d : disc X δ x ⟶ H.X, incl X δ x ≫ d = a x at ha
  have h := eventually_cofinite.mp ha
  let s := h.toFinset.image Subtype.val
  have hs (t : s) : IsClosed ({t.val} : Set X.left) := by
    obtain ⟨x,_,e⟩ := Finset.mem_image.mp t.property
    rw [← e]
    exact x.property
  obtain ⟨F,p,hp⟩ := glue_marked X δ a s hs
  have hex (x : Places X) : ∃ q : disc X δ x ⟶ F.X,
      a x • (incl X δ x ≫ q) = branch X δ x ≫ genericOpen X s hs ≫ p := by
    by_cases hx : x.val ∈ s
    · exact hp x hx
    have hd : ∃ d : disc X δ x ⟶ H.X, incl X δ x ≫ d = a x := by
      by_contra hn
      exact hx (Finset.mem_image.mpr ⟨x,(Set.Finite.mem_toFinset _).mpr hn,rfl⟩)
    obtain ⟨d,hd⟩ := hd
    let u := discOpen X δ s hs x hx
    have : IsOpenImmersion (away X (coeffs k) s hs).hom := by
      change IsOpenImmersion (Scheme.Opens.ι _)
      infer_instance
    have he : incl X δ x ≫ u = branch X δ x ≫ genericOpen X s hs := by
      apply Over.OverMorphism.ext
      apply (cancel_mono (away X (coeffs k) s hs).hom).mp
      rw [Over.w,Over.w]
    exact ⟨d⁻¹ • (u ≫ p), by rw [ModObj.comp_smul,GrpObj.comp_inv,hd,smul_inv_smul,
      ← Category.assoc,he,Category.assoc]⟩
  choose q hq using hex
  exact ⟨F,genericOpen X s hs ≫ p,q,hq⟩

end CurveFrame
end Langlands.Endoscopy.Weighted
