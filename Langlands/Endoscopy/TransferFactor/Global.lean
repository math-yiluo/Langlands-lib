import Langlands.Endoscopy.TransferFactor.GlobalEmbedding

/-! # The adelic transfer factor of Langlands and Shelstad -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe v w

variable {F : Type} [Field F] [NumberField F]
    {G G₀ H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G₀.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G₀.X.hom] [LocallyOfFiniteType H.X.hom]
    {W : Type v} [Group W] [TopologicalSpace W]
    {Wv : Places F → Type w} [∀ v, Group (Wv v)] [∀ v, TopologicalSpace (Wv v)]
    (p : LiftedTwist F G G₀) (E : TransferData F G₀ H W Wv)

/-- The auxiliary pair in LS §6.3. Both elements are rational. -/
structure Reference where
  γH : Lie.AffinePoints H F
  γG : Lie.AffinePoints G F
  image : IsAdelicImage p E γH (diagonal F G γG)

variable (r : Reference p E) (γH : Lie.AffinePoints H F) (δ : AdelicGroupPoints F G)

open Classical in
/-- The single-torus value after allowing all rational admissible embeddings,
extended by zero if there is no value. -/
def d : ℂ :=
  if h : ∃ z, HasDValue p E γH δ z then (h.choose : ℂ) else 0

/-- The adelic transfer factor normalized at `r`. -/
def deltaWith : ℂ := d p E r.γH (diagonal F G r.γG) / d p E γH δ

open Classical in
/-- The adelic transfer factor. LS prescribes zero in the absence of any
rational reference pair. -/
def deltaA : ℂ :=
  if h : Nonempty (Reference p E) then deltaWith p E (Classical.choice h) γH δ else 0

theorem d_eq (hu : ∃! z, HasDValue p E γH δ z) {v : ℂˣ} (hv : HasDValue p E γH δ v) :
    d p E γH δ = (v : ℂ) := by
  rw [d, dite_eq_left hu.exists, hu.unique hu.exists.choose_spec hv]

theorem d_eq_zero_iff : d p E γH δ = 0 ↔ ¬ ∃ z, HasDValue p E γH δ z := by
  unfold d
  split <;> simp_all

theorem d_of_not_image (h : ¬ IsAdelicImage p E γH δ) : d p E γH δ = 0 := by
  apply (d_eq_zero_iff p E γH δ).2
  exact fun ⟨_, hv⟩ => h (HasDValue.image p E γH δ hv)

theorem deltaWith_of_not_image (h : ¬ IsAdelicImage p E γH δ) :
    deltaWith p E r γH δ = 0 := by
  rw [deltaWith, d_of_not_image p E γH δ h, div_zero]

theorem deltaA_of_not_image (h : ¬ IsAdelicImage p E γH δ) : deltaA p E γH δ = 0 := by
  unfold deltaA
  split
  · exact deltaWith_of_not_image _ _ _ _ _ h
  · rfl

theorem deltaA_of_no_reference (h : ¬ Nonempty (Reference p E)) : deltaA p E γH δ = 0 := by
  rw [deltaA, dite_eq_right h]

/-- Recover the value at a specified admissible embedding from uniqueness of
the value in the graph, provided there is a value at this embedding. -/
theorem d_eq_dAt (hu : ∃! z, HasDValue p E γH δ z)
    (c : TorusImage E γH) (hc : c.Strong)
    (e : DualTorusEmbedding E.D.datum ((p.choice c.a).lattice (AlgebraicClosure F)))
    (he : c.IsDual e) (hv : ∃ z, HasDValueAt p c.a c.image δ e.sT z) :
    d p E γH δ = dAt p c.a c.image δ e.sT := by
  rw [dAt, dite_eq_left hv]
  exact d_eq p E _ _ hu ⟨c, e, hc, he, hv.choose_spec⟩

end Langlands.Endoscopy.TransferFactor.Global
