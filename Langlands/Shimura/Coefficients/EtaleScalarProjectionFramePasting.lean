import Langlands.Shimura.Coefficients.ConstantScalarRestriction
import Langlands.Shimura.Coefficients.EtaleFrameEvaluationDetection
import Langlands.Geometry.EtaleScalarExtension

/-! # Scalar projections and coefficient maps in local frames -/

noncomputable section

namespace Langlands.Shimura.Coefficients

open _root_.AlgebraicGeometry _root_.CategoryTheory
open Opposite
open Langlands.Geometry.EtaleCohomologyAction
open Langlands.Geometry.EtaleDerivedSections

universe u v

set_option autoImplicit false
set_option hygiene false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) {Z : Scheme.{u}}

local notation "ModR" => ModuleCat.{u} R
local notation "ModS" => ModuleCat.{u} S
local notation "extend" => ModuleCat.extendScalars.{u, u, u} φ
local notation "res" => ModuleCat.restrictScalars.{u} φ
local notation "adj" => ModuleCat.extendRestrictScalarsAdj.{u, u, u} φ
local notation "E" => sheafExtendScalars φ Z
local notation "η" => sheafExtensionUnit φ Z
local notation "γ" => constantRestrictScalarsIso Z.smallEtaleTopology φ
local notation "C[" A "]" => constantSheaf Z.smallEtaleTopology (ModuleCat.{u} A)
local notation "sections[" A "," Q "]" =>
  sheafToPresheaf Z.smallEtaleTopology (ModuleCat.{u} A) ⋙
    (evaluation _ _).obj (op Q)

variable {M : ModR} {N : ModS}

/-- Evaluate a scalar projection after the tensor unit and identify the restricted
constant coefficient sheaf on the chart. -/
def scalarProjectionAdjointSectionEvaluation {F : ModuleSheaf Z R} {L : ModuleSheaf Z S}
    {Q : Z.Etale} (p : (E).obj F ⟶ L)
    (l : L.obj.obj (op Q) ⟶ ((C[S]).obj N).obj.obj (op Q)) :
    F.obj.obj (op Q) ⟶ ((C[R]).obj ((res).obj N)).obj.obj (op Q) :=
  ((η).app F).hom.app (op Q) ≫ (res).map (p.hom.app (op Q)) ≫ (res).map l ≫
    ((γ).hom.app N).hom.app (op Q)

local notation "eval" => scalarProjectionAdjointSectionEvaluation φ

private theorem scalarProjectionAdjointSectionEvaluation_nsmul
    {F : ModuleSheaf Z R} {L : ModuleSheaf Z S} {Q : Z.Etale}
    (p : (E).obj F ⟶ L) (l : L.obj.obj (op Q) ⟶ ((C[S]).obj N).obj.obj (op Q)) (a : ℕ) :
    eval (a • p) l = a • eval p l := by
  unfold scalarProjectionAdjointSectionEvaluation
  let : (sections[S,Q]).Additive := ⟨by intros; rfl⟩
  change _ ≫ (res).map ((sections[S,Q]).map (a • p)) ≫ _ = _
  rw [Functor.map_nsmul, Functor.map_nsmul]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul]
  rfl

private theorem adjoint_intertwine (q : (extend).obj M ⟶ N) (m : M ⟶ M) (n : N ⟶ N)
    (a b : ℕ) (h : a • ((extend).map m ≫ q) = b • (q ≫ n)) :
    a • (m ≫ (adj).homEquiv M N q) = b • ((adj).homEquiv M N q ≫ (res).map n) := by
  have h' := congrArg ((adj).homEquiv M N) h
  have hu := (adj).unit.naturality m
  change m ≫ (adj).unit.app M = (adj).unit.app M ≫ (res).map ((extend).map m) at hu
  simp only [Adjunction.homEquiv_unit, Functor.map_nsmul, Functor.map_comp,
    Preadditive.comp_nsmul, Category.assoc] at h' ⊢
  rw [← reassoc_of% hu] at h'
  exact h'

variable {F₁ F₂ : ModuleSheaf Z R} {L₁ L₂ : ModuleSheaf Z S}
variable (f : F₂ ⟶ F₁) (g : L₂ ⟶ L₁)
variable (p₁ : (E).obj F₁ ⟶ L₁) (p₂ : (E).obj F₂ ⟶ L₂)
variable (q : (extend).obj M ⟶ N) (m : M ⟶ M) (n : N ⟶ N) (a b : ℕ)
variable (h : a • ((extend).map m ≫ q) = b • (q ≫ n))

local notation "Rsec" Q:arg => ((C[R]).obj M).obj.obj (op Q)
local notation "Ssec" Q:arg => ((C[S]).obj N).obj.obj (op Q)
local notation "constR" Q:arg u:arg => ((C[R]).map u).hom.app (op Q)
local notation "constS" Q:arg u:arg => ((C[S]).map u).hom.app (op Q)
local notation "qAdj" => (adj).homEquiv M N q

include h in
private theorem scalarProjection_frame_pasting {Q : Z.Etale}
    (r₁ : F₁.obj.obj (op Q) ⟶ Rsec Q) (r₂ : F₂.obj.obj (op Q) ⟶ Rsec Q)
    (l₁ : L₁.obj.obj (op Q) ⟶ Ssec Q) (l₂ : L₂.obj.obj (op Q) ⟶ Ssec Q)
    (hp₁ : eval p₁ l₁ = r₁ ≫ constR Q qAdj) (hp₂ : eval p₂ l₂ = r₂ ≫ constR Q qAdj)
    (hf : f.hom.app (op Q) ≫ r₁ = r₂ ≫ constR Q m)
    (hg : g.hom.app (op Q) ≫ l₁ = l₂ ≫ constS Q n) :
    eval (a • ((E).map f ≫ p₁)) l₁ = eval (b • (p₂ ≫ g)) l₁ := by
  have hu := congrArg (fun t => t.hom.app (op Q)) ((η).naturality f)
  change f.hom.app (op Q) ≫ ((η).app F₁).hom.app (op Q) =
    ((η).app F₂).hom.app (op Q) ≫ (res).map (((E).map f).hom.app (op Q)) at hu
  have hc := congrArg (fun t => t.hom.app (op Q)) ((γ).hom.naturality n)
  change (res).map (constS Q n) ≫ ((γ).hom.app N).hom.app (op Q) =
    ((γ).hom.app N).hom.app (op Q) ≫ constR Q ((res).map n) at hc
  have hleft : eval ((E).map f ≫ p₁) l₁ = r₂ ≫ constR Q (m ≫ qAdj) := by
    unfold scalarProjectionAdjointSectionEvaluation
    change _ ≫ (res).map (((E).map f).hom.app (op Q) ≫ p₁.hom.app (op Q)) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, ← reassoc_of% hu]
    change f.hom.app (op Q) ≫ eval p₁ l₁ = _
    rw [hp₁, ← Category.assoc, hf]
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, Category.assoc]
  have hright : eval (p₂ ≫ g) l₁ = r₂ ≫ constR Q (qAdj ≫ (res).map n) := by
    unfold scalarProjectionAdjointSectionEvaluation
    change _ ≫ (res).map (p₂.hom.app (op Q) ≫ g.hom.app (op Q)) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, ← (res).map_comp_assoc (g.hom.app (op Q)) l₁,
      hg, (res).map_comp_assoc, hc]
    simpa only [scalarProjectionAdjointSectionEvaluation, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc] using
      congrArg (fun t => t ≫ constR Q ((res).map n)) hp₂
  rw [scalarProjectionAdjointSectionEvaluation_nsmul,
    scalarProjectionAdjointSectionEvaluation_nsmul, hleft, hright]
  let : (sections[R,Q]).Additive := ⟨by intros; rfl⟩
  have hq := congrArg (fun t => r₂ ≫ ((C[R] ⋙ sections[R,Q]).map t))
    (adjoint_intertwine φ q m n a b h)
  simp only [Functor.map_nsmul, Preadditive.comp_nsmul] at hq
  exact hq

include h in
/-- A weighted identity of the coefficient maps in local frames gives the same
identity for the scalar projection square of sheaves. -/
theorem scalarProjection_intertwine_of_cover_charts
    {ι : Type v} {Y : ι → Z.Etale} (hY : Z.smallEtaleTopology.CoversTop Y)
    (frames : ∀ {Q : Z.Etale} (i : ι), (Q ⟶ Y i) →
      ∃ (r₁ : F₁.obj.obj (op Q) ⟶ Rsec Q) (r₂ : F₂.obj.obj (op Q) ⟶ Rsec Q)
        (l₁ : L₁.obj.obj (op Q) ⟶ Ssec Q) (l₂ : L₂.obj.obj (op Q) ⟶ Ssec Q),
        IsIso l₁ ∧ eval p₁ l₁ = r₁ ≫ constR Q qAdj ∧ eval p₂ l₂ = r₂ ≫ constR Q qAdj ∧
          f.hom.app (op Q) ≫ r₁ = r₂ ≫ constR Q m ∧
          g.hom.app (op Q) ≫ l₁ = l₂ ≫ constS Q n) :
    a • ((E).map f ≫ p₁) = b • (p₂ ≫ g) := by
  apply (sheafExtensionHomEquiv φ Z F₂ L₁).injective
  rw [sheafExtensionHomEquiv_apply, sheafExtensionHomEquiv_apply]
  apply moduleSheaf_hom_ext_of_cover_charts hY
  intro Q i x
  obtain ⟨r₁, r₂, l₁, l₂, hIso, hp₁, hp₂, hf, hg⟩ := frames i x
  let : IsIso l₁ := hIso
  let e := ((γ).app N)
  have : IsIso (e.hom.hom.app (op Q)) :=
    inferInstanceAs (IsIso ((sections[R,Q]).map e.hom))
  apply (cancel_mono ((res).map l₁ ≫ e.hom.hom.app (op Q))).1
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  exact scalarProjection_frame_pasting φ f g p₁ p₂ q m n a b h r₁ r₂ l₁ l₂ hp₁ hp₂ hf hg

end Langlands.Shimura.Coefficients
