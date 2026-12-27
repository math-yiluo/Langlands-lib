import Langlands.Stabilization.Ordinary.Spectral.SphericalColumns
import Langlands.Stabilization.Ordinary.Spectral.OutsideColumns

/-! From the adelic discrete cancellation to the restriction of the full columns. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 110000

open Set MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction

open LeviInputs.Level DiscreteInduction
attribute [local instance] OrbitRows.rep GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType

universe d r p v w u z k m l n b
variable {F : Type} [Field F] [NumberField F] {A : OrbitRows.{d,r,p,v,w} F}
    {H : A.Induction} (E : OrbitMeasure.Extension H.parts)
    {t : ℝ} (G : GlobalLabels.{u} A.families t)
    {J : Type z} {B : Diagram.{u,z} F J} {P : Diagram.Parameters.{u,z,k} B}
    (C : Diagram.Parameters.Characters.{u,z,k,m} P)

def targetLabels : ↥(G.labels A.levi).disc ↪ A.Label :=
  (G.classes A.levi).symm.toEmbedding.trans
    ((⟨Subtype.val, Subtype.val_injective⟩ : ↥(A.families.disc A.levi) ↪ _).trans E.embed)

def leviLabels (M : ↥(Iio A.levi)) :
    ↥(G.labels M.val).disc ↪ A.representations.disc M.val :=
  (G.classes M.val).symm.toEmbedding.trans (E.disc M)

/-- Placement of the spherical pairs at the target and the proper
Levis in the coordinates of an adelic diagram. -/
structure Placement where
  site : J
  place : ↥(Iio A.levi) → J
  target : Type l
  targetMap : (G.labels A.levi).Label ↪ target
  pairs : C.SphericalPairs site (G.labels A.levi) (targetLabels E G) targetMap
  diagonal : ∀ y, H.discrete y = ∑' c, pairs.pair y c
  Label : ↥(Iio A.levi) → Type n
  outside : ∀ M, (G.labels M.val).Label ↪ Label M
  localPairs : ∀ M, C.SphericalPairs (place M) (G.labels M.val) (leviLabels E G M) (outside M)
  ratio : ∀ a : OrbitMeasure.Parameter A.level A.levi, Label a.1 → ℂ

namespace Placement

variable {E G C} (Q : Placement E G C)

def terms : OrbitMeasure.Outside A.representations where
  Label := Q.Label
  disc M := (Q.localPairs M).pair
  ratio := Q.ratio

def label (M : ↥(Iio A.levi)) (ρ : A.families.disc M.val) : G.Fibre ρ ↪ Q.Label M :=
  (⟨(G.labels M.val).label (G.classes M.val ρ),
    (G.labels M.val).label_injective (G.classes M.val ρ)⟩ :
    G.Fibre ρ ↪ (G.labels M.val).Label).trans (Q.outside M)

variable (D : OutsideData G)

def Ratios : Prop :=
  ∀ (a : OrbitMeasure.Parameter A.level A.levi) ρ σ, Q.ratio a (Q.label a.1 ρ σ) =
    D.ratio a.1.val A.levi σ.val (D.parameter a.1.property.le a.2)

theorem target_eq (hc : C.Cancelled Q.site t) (π : A.level.Rep A.levi) :
    H.discrete (E.embed π) = InducingSum.diagonal G A.levi π := by
  rw [Q.diagonal, InducingSum.diagonal]
  split
  · rename_i hπ
    let ρ : A.families.disc A.levi := ⟨π,hπ⟩
    have he : targetLabels E G (G.classes A.levi ρ) = E.embed π := by
      change E.embed ((G.classes A.levi).symm (G.classes A.levi ρ)).val = _
      rw [Equiv.symm_apply_apply]
    rw [← he]
    exact Q.pairs.diagonal hc _
  · rename_i hπ
    have hn : E.embed π ∉ range (targetLabels E G) := by
      rintro ⟨ρ,hρ⟩
      have he : ((G.classes A.levi).symm ρ).val = π := E.embed.injective hρ
      exact hπ (he ▸ ((G.classes A.levi).symm ρ).property)
    simp only [Q.pairs.off hc hn, tsum_zero]

theorem off (hc : C.Cancelled Q.site t) (y : A.Label) (hy : y ∉ range E.embed) :
    H.discrete y = 0 := by
  have hn : y ∉ range (targetLabels E G) := by
    rintro ⟨ρ,hρ⟩
    exact hy ⟨((G.classes A.levi).symm ρ).val,hρ⟩
  rw [Q.diagonal]
  simp only [Q.pairs.off hc hn, tsum_zero]

def agreement (hl : ∀ M, C.Cancelled (Q.place M) t) (hr : Q.Ratios D) :
    E.Agreement Q.terms D where
  label := Q.label
  same M ρ σ := by
    have he : leviLabels E G M (G.classes M.val ρ) = E.disc M ρ :=
      congrArg (E.disc M) ((G.classes M.val).symm_apply_apply ρ)
    change (Q.localPairs M).pair (E.disc M ρ) _ = _
    rw [← he]
    exact (Q.localPairs M).at_label (hl M) (G.classes M.val ρ) σ
  extra M ρ c hc := by
    have he : leviLabels E G M (G.classes M.val ρ) = E.disc M ρ :=
      congrArg (E.disc M) ((G.classes M.val).symm_apply_apply ρ)
    change (Q.localPairs M).pair (E.disc M ρ) c = 0
    rw [← he]
    exact (Q.localPairs M).extra (hl M) (G.classes M.val ρ) hc
  missing M j hj := by
    apply (Q.localPairs M).off (hl M)
    rintro ⟨ρ,hρ⟩
    exact hj ⟨(G.classes M.val).symm ρ,hρ⟩
  ratio := hr

def restriction (hc : C.Cancelled Q.site t) (hl : ∀ M, C.Cancelled (Q.place M) t)
    (hr : Q.Ratios D) : H.RestrictionData D where
  extension := E
  outside := Q.terms
  agrees := Q.agreement D hl hr
  diagonal := Q.target_eq hc
  extra := Q.off hc

variable (hc : C.Cancelled Q.site t) (hl : ∀ M, C.Cancelled (Q.place M) t)
    (hr : Q.Ratios D) (h : H.Compatible)
    (U : ∀ a, H.Branches.{d,r,p,v,w,b} a) (X : ∀ a, (U a).Extensions Q.terms)
    (hi : ∀ a, (X a).Identities) (ha : ∀ a, Summable (U a).term)

include hc hl hr h hi ha

theorem comparison (lower : ∀ j, A.coeff j = H.predicted j) :
    (∀ π, A.coefficient (E.embed π) = spectralCoefficient D A.levi π) ∧
      ∀ y, y ∉ range E.embed → A.coefficient y = 0 :=
  (Q.restriction D hc hl hr).comparison h (H.onLevi_eq Q.terms U X hi ha) lower

theorem support (p : A.Datum) (hp : A.weight p ≠ 0) (I : (A.matrix p).Inverse)
    (hf : (A.matrix p).HasColumns (A.coeff p))
    (lower : ∀ j, j ≠ p → A.coeff j = H.predicted j)
    (inside : ∀ π, A.coefficient (E.embed π) = spectralCoefficient D A.levi π)
    (outside : ∀ y, y ∉ range E.embed → A.coefficient y = 0)
    {s : Set (A.Φ p)} (hd : Function.support (H.disc p) ⊆ s)
    (hs : ∀ a, H.weight p a ≠ 0 → (A.stable p).inducedLabel a ∈ s) :
    Function.support (A.coeff p) ⊆ s :=
  (Q.restriction D hc hl hr).principal_support h (H.onLevi_eq Q.terms U X hi ha)
    p hp I hf lower ⟨inside,outside⟩ hd hs

end Placement
end Langlands.Stabilization.Ordinary.Spectral.OrbitRows.Induction
