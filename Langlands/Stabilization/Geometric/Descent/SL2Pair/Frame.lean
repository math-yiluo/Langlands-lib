import Langlands.Stabilization.Geometric.Descent.SingleComponent
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Integral
import Langlands.GroupScheme.Rational.SimplyConnectedTensorProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected

/-! # Single components for the special linear group and its square -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

open SingleComponent

variable (F : Type u) [Field F] [CharZero F]

def factorComponent : Component F :=
  ofSimplyConnected (SpecialLinear.isSimplyConnected (Fin 2) F)

omit [CharZero F] in
theorem simplyConnected : IsSimplyConnected (group F) :=
  simplyConnectedTensor F _ _ (SpecialLinear.isSimplyConnected (Fin 2) F)
    (SpecialLinear.isSimplyConnected (Fin 2) F)

def component : Component F := ofSimplyConnected (simplyConnected F)

/-- Hilbert 90 with the determinant-one condition, in geometric points. -/
def Hilbert90Statement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k]
    (c : Field.absoluteGaloisGroup k → (barSpec k ⟶ (factor k).X)),
    IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)) →
      ∃ g : barSpec k ⟶ (factor k).X, ∀ σ, g * c σ = galArrow σ ≫ g

private theorem trivialImage_of_solutions {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsSimplyConnected G)
    (solve : ∀ c : Field.absoluteGaloisGroup F → (barSpec F ⟶ G.X),
      IsLocallyConstant c → (∀ σ τ, c (σ * τ) = c σ * (galArrow σ ≫ c τ)) →
        ∃ g : barSpec F ⟶ G.X, ∀ σ, g * c σ = galArrow σ ≫ g) :
    trivialImage (ofSimplyConnected hG) := by
  intro c hc
  change Field.absoluteGaloisGroup F → (barSpec F ⟶ G.X) at c
  obtain ⟨g, hg⟩ := solve c hc.1 hc.2
  refine ⟨g, fun σ => ?_⟩
  change (1 : barSpec F ⟶ G.X) ≫ (𝟙 G ≫ 𝟙 G).hom.hom =
    g * (c σ ≫ (𝟙 G ≫ 𝟙 G).hom.hom) * (galArrow σ ≫ g)⁻¹
  rw [Category.id_comp, Grp.id_hom_hom, Category.comp_id, Category.comp_id, hg, mul_inv_cancel]

theorem factor_trivialImage (h : Hilbert90Statement.{u}) : trivialImage (factorComponent F) :=
  trivialImage_of_solutions F _ (h F)

theorem component_trivialImage (h : Hilbert90Statement.{u}) : trivialImage (component F) := by
  apply trivialImage_of_solutions F (simplyConnected F)
  intro c hc hmul
  let e := productPointsEquiv (factor F) (factor F) (barSpec F)
  have he (σ τ : Field.absoluteGaloisGroup F) :
      e (c (σ * τ)) =
        e (c σ) * (galArrow σ ≫ (e (c τ)).1, galArrow σ ≫ (e (c τ)).2) := by
    rw [hmul, map_mul]
    exact congrArg (e (c σ) * ·) (productPointsEquiv_naturality _ _ _ _)
  obtain ⟨a, ha⟩ := h F (fun σ => (e (c σ)).1) (hc.comp fun x => (e x).1)
    (fun σ τ => congrArg Prod.fst (he σ τ))
  obtain ⟨b, hb⟩ := h F (fun σ => (e (c σ)).2) (hc.comp fun x => (e x).2)
    (fun σ τ => congrArg Prod.snd (he σ τ))
  refine ⟨e.symm (a, b), fun σ => e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]
  change (a, b) * e (c σ) = productPointsEquiv _ _ _ (galArrow σ ≫ e.symm (a, b))
  rw [productPointsEquiv_naturality]
  change (a, b) * e (c σ) =
    (galArrow σ ≫ (e (e.symm (a, b))).1, galArrow σ ≫ (e (e.symm (a, b))).2)
  rw [e.apply_symm_apply]
  exact Prod.ext (ha σ) (hb σ)

def kFamily (h : Hilbert90Statement.{u}) : KFamily F :=
  family (component F) (component_trivialImage F h)

/-- The same product comparison is used on the group and on its cover. -/
def componentLocalization (K : Type u) [Field K] [CharZero K] [Algebra F K] :
    ComponentLocalization (component F) (component K) where
  iso := changeIso F K
  isoSC := changeIso F K
  lift := by
    change (changeIso F K).hom ≫ 𝟙 (group K) ≫ 𝟙 (group K) =
      (GroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 (group F) ≫ 𝟙 (group F)) ≫
        (changeIso F K).hom
    simp

end Langlands.Stabilization.Geometric.Descent.SL2Pair
