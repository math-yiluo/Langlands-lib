import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect

/-! # Functoriality of sections of normalization quotients -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.AlgebraicGeometry.Defect
open Modules.DerivedSections

variable {Y Z Y' Z' Y'' Z'' : Scheme.{u}} {ξ : Z ⟶ Y} {ξ' : Z' ⟶ Y'} {ξ'' : Z'' ⟶ Y''}
  {f : Y ⟶ Y'} {p : Z ⟶ Z'} {g : Y' ⟶ Y''} {q : Z' ⟶ Z''}

/-- Pullback of global sections by a square of schemes. -/
def pull (h : p ≫ ξ' = ξ ≫ f) (x : Γ(normalizationQuotient ξ', ⊤)) :
    Γ(normalizationQuotient ξ, ⊤) := ((normalizationQuotientTransport ξ ξ' f p h).app ⊤).hom x

@[reassoc]
lemma transport_π (h : p ≫ ξ' = ξ ≫ f) :
    normalizationQuotientπ ξ' ≫ normalizationQuotientTransport ξ ξ' f p h =
    pushforwardStructureTransport ξ ξ' f p h ≫
      (Scheme.Modules.pushforward f).map (normalizationQuotientπ ξ) := cokernel.π_desc ..

local instance epi_π (ξ : Z ⟶ Y) : Epi (normalizationQuotientπ ξ) :=
  inferInstanceAs (Epi (cokernel.π (structureToPushforward ξ)))

lemma pull_id (x : Γ(normalizationQuotient ξ, ⊤)) :
    pull (show 𝟙 Z ≫ ξ = ξ ≫ 𝟙 Y by simp) x = x := by
  have h : normalizationQuotientTransport ξ ξ (𝟙 Y) (𝟙 Z) (by simp) =
      (Scheme.Modules.pushforwardId Y).inv.app (normalizationQuotient ξ) := by
    apply (cancel_epi (normalizationQuotientπ ξ)).mp
    rw [transport_π]
    apply Scheme.Modules.hom_ext
    intro U
    ext r
    have hid : ((𝟙 Z : Z ⟶ Z).appLE (ξ ⁻¹ᵁ U) ((𝟙 Z : Z ⟶ Z) ⁻¹ᵁ (ξ ⁻¹ᵁ U)) le_rfl).hom r = r := by
      rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
      rfl
    exact congrArg ((normalizationQuotientπ ξ).app U).hom hid
  unfold pull
  rw [h]
  rfl

lemma pull_comp (h : p ≫ ξ' = ξ ≫ f) (k : q ≫ ξ'' = ξ' ≫ g)
    (x : Γ(normalizationQuotient ξ'', ⊤)) :
    pull h (pull k x) = pull (show (p ≫ q) ≫ ξ'' = ξ ≫ f ≫ g by
      rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]) x := by
  let w : (p ≫ q) ≫ ξ'' = ξ ≫ f ≫ g := by rw [Category.assoc, k, ← Category.assoc, h, Category.assoc]
  have hs : pushforwardStructureTransport ξ' ξ'' g q k ≫
      (Scheme.Modules.pushforward g).map (pushforwardStructureTransport ξ ξ' f p h) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app _ =
        pushforwardStructureTransport ξ ξ'' (f ≫ g) (p ≫ q) w := by
    apply Scheme.Modules.hom_ext
    intro U
    ext r
    have e₁ : ξ' ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ q ⁻¹ᵁ (ξ'' ⁻¹ᵁ U) := by
      change (ξ' ≫ g) ⁻¹ᵁ U ≤ (q ≫ ξ'') ⁻¹ᵁ U
      rw [k]
    have e₂ : ξ ⁻¹ᵁ (f ⁻¹ᵁ (g ⁻¹ᵁ U)) ≤ p ⁻¹ᵁ (ξ' ⁻¹ᵁ (g ⁻¹ᵁ U)) := by
      change (ξ ≫ f) ⁻¹ᵁ (g ⁻¹ᵁ U) ≤ (p ≫ ξ') ⁻¹ᵁ (g ⁻¹ᵁ U)
      rw [h]
    exact congrArg (fun t => t.hom r) (Scheme.Hom.appLE_comp_appLE p q _ _ _ e₁ e₂)
  have hc : normalizationQuotientTransport ξ' ξ'' g q k ≫
      (Scheme.Modules.pushforward g).map (normalizationQuotientTransport ξ ξ' f p h) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app _ =
        normalizationQuotientTransport ξ ξ'' (f ≫ g) (p ≫ q) w := by
    apply (cancel_epi (normalizationQuotientπ ξ'')).mp
    rw [transport_π_assoc, transport_π, ← Functor.map_comp_assoc, transport_π,
      Functor.map_comp, Category.assoc, ← hs]
    simp only [Category.assoc]
    have t := (Scheme.Modules.pushforwardComp f g).hom.naturality (normalizationQuotientπ ξ)
    simp only [Functor.comp_map] at t
    rw [t]
  exact congrArg (fun t => (t.app ⊤).hom x) hc

lemma pull_square (h : p ≫ ξ' = ξ ≫ f) (k : q ≫ ξ'' = ξ' ≫ g)
    {D E : Scheme.{u}} {δ : E ⟶ D} {a : Y ⟶ D} {b : D ⟶ Y''} {c : Z ⟶ E} {d : E ⟶ Z''}
    (u : c ≫ δ = ξ ≫ a) (v : d ≫ ξ'' = δ ≫ b) (w : f ≫ g = a ≫ b) (w' : p ≫ q = c ≫ d)
    (x : Γ(normalizationQuotient ξ'', ⊤)) : pull h (pull k x) = pull u (pull v x) := by
  rw [pull_comp, pull_comp]
  congr 1

abbrev Sections {R : Type u} [CommRing R] (y : Y ⟶ Spec (.of R)) (ξ : Z ⟶ Y) :=
  (relativeGlobalSections y).obj (normalizationQuotient ξ)

variable {R : Type u} [CommRing R] {y : Y ⟶ Spec (.of R)} {y' : Y' ⟶ Spec (.of R)}

/-- Transport over the identity is linear. -/
def linear (h : p ≫ ξ' = ξ ≫ f) (hy : f ≫ y' = y) : Sections y' ξ' →ₗ[R] Sections y ξ where
  toFun := pull h
  map_add' := map_add _
  map_smul' c s := by
    let st {V : Scheme.{u}} (v : V ⟶ Spec (.of R)) : R →+* Γ(V, ⊤) :=
      v.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom
    have key : (f.app ⊤).hom (st y' c) = st y c := congrArg (fun g => st g c) hy
    refine (Scheme.Modules.Hom.app_smul (normalizationQuotientTransport ξ ξ' f p h)
      (st y' c) s).trans ?_
    change (show Γ(normalizationQuotient ξ, f ⁻¹ᵁ ⊤) from
      (f.app ⊤).hom (st y' c) • (show Γ(normalizationQuotient ξ, f ⁻¹ᵁ ⊤) from
        ((normalizationQuotientTransport ξ ξ' f p h).app ⊤).hom s)) = _
    rw [key]
    rfl

lemma bijective_pull (h : p ≫ ξ' = ξ ≫ f) [IsIso p] [IsIso f] : Function.Bijective (pull h) := by
  have k : inv p ≫ ξ = ξ' ≫ inv f := by rw [IsIso.inv_comp_eq, ← Category.assoc, h,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine Function.bijective_iff_has_inverse.mpr ⟨pull k, fun x => ?_, fun x => ?_⟩
  · rw [pull_comp]
    exact (show _ = _ from by convert! pull_id x using 1; congr 1 <;> simp)
  · rw [pull_comp]
    exact (show _ = _ from by convert! pull_id x using 1; congr 1 <;> simp)

end Langlands.AlgebraicGeometry.Defect
