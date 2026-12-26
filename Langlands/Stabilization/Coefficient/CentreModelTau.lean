import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.Cohomology.Profinite.Cup.Corestriction
import Langlands.Stabilization.Elliptic.RegularOrbitalDataProof

/-! # Invariance and positivity of the relative Tamagawa factor of a centre model -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open _root_.CategoryTheory Endoscopy.LocalDuality Endoscopy.Parameter Galois GaloisCohomology
open ProfiniteCohomology Multiplicative

set_option autoImplicit false

universe u

variable {F : Type} [Field F]

section Sha

private theorem local_zero {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (φ : P →ₜ* Gal(AlgebraicClosure F/F)) {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
    [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (x : cohomology A 1)
    (hx : ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Gal(AlgebraicClosure F/F)) A)) 1 x = 0) :
    ProfiniteCohomology.map φ (𝟙 (Rep.res (φ : P →* Gal(AlgebraicClosure F/F)) B)) 1
      (coeffMap f 1 x) = 0 := by
  rw [map_coeffMap, Category.comp_id,
    ← Category.id_comp ((Rep.resFunctor (φ : P →* Gal(AlgebraicClosure F/F))).map f),
    ← cohomologyMap_map, hx, map_zero]

variable [NumberField F]

/-- A morphism of smooth representations maps classes that are locally trivial at the finite
and real places to such classes. -/
def shaMap {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)} [IsSmoothRep A] [IsSmoothRep B] (f : A ⟶ B) :
    absoluteSha (PlaceEmbeddings.standard F) A 1 →+
      absoluteSha (PlaceEmbeddings.standard F) B 1 :=
  ((coeffMap f 1).hom.toAddMonoidHom.comp
    (absoluteSha (PlaceEmbeddings.standard F) A 1).subtype).codRestrict _ (by
      intro x
      obtain ⟨hfin, hinf⟩ := (mem_absoluteSha _ _).mp x.property
      apply (mem_absoluteSha _ _).mpr
      exact ⟨fun v => local_zero (decompositionHom _ ((PlaceEmbeddings.standard F).finite v))
        f x.val (hfin v), fun v hv => local_zero
          (decompositionHom _ ((PlaceEmbeddings.standard F).infinite v)) f x.val (hinf v hv)⟩)

theorem shaMap_comp_apply {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
    [IsSmoothRep A] [IsSmoothRep B]
    (f : A ⟶ B) (g : B ⟶ A) (h : f ≫ g = 𝟙 A)
    (x : absoluteSha (PlaceEmbeddings.standard F) A 1) : shaMap g (shaMap f x) = x := by
  apply Subtype.ext
  change (coeffMap g 1).hom ((coeffMap f 1).hom x.val) = x.val
  rw [← ModuleCat.comp_apply, ← coeffMap_comp, h, coeffMap_id, ModuleCat.id_apply]

/-- Isomorphic smooth representations have localization kernels of the same order. -/
theorem card_absoluteSha_congr {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)}
    [IsSmoothRep A] [IsSmoothRep B] (f : A ≅ B) :
    Nat.card (absoluteSha (PlaceEmbeddings.standard F) A 1) =
      Nat.card (absoluteSha (PlaceEmbeddings.standard F) B 1) :=
  Nat.card_congr ⟨shaMap f.hom, shaMap f.inv, shaMap_comp_apply f.hom f.inv f.hom_inv_id,
    shaMap_comp_apply f.inv f.hom f.inv_hom_id⟩

end Sha

namespace CentreModel

variable {W : Type u} [Group W] {n : ℕ} {p : W →* Gal(AlgebraicClosure F/F)}
  {B : Subgroup (ComplexGL n × W)} {Z : Subgroup (ComplexGL n)}
  (C C' : CentreModel p B Z)

/-- The change of evaluation coordinates between two centre models of the same centre. -/
def evalChange : (Multiplicative C.M →* ℂˣ) ≃* (Multiplicative C'.M →* ℂˣ) :=
  C.eval.symm.trans C'.eval

theorem evalChange_apply (κ : Multiplicative C.M →* ℂˣ) :
    C.evalChange C' κ = C'.eval (C.eval.symm κ) := rfl

theorem evalChange_evalChange (κ : Multiplicative C.M →* ℂˣ) :
    C'.evalChange C (C.evalChange C' κ) = κ := by
  rw [evalChange_apply, evalChange_apply, MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]

/-- The conjugation by an element `b` of `B` is the same automorphism of `Z` in both
coordinates: if `κ₁` is the transform of `κ` by `b` in the first model, then so are their
images in the second model. -/
theorem evalChange_action {b : ComplexGL n × W} (hb : b ∈ B)
    (κ κ₁ : Multiplicative C.M →* ℂˣ) (h : ∀ m, κ₁ (ofAdd (C.ρ (p b.2) m)) = κ (ofAdd m))
    (m' : C'.M) :
    C.evalChange C' κ₁ (ofAdd (C'.ρ (p b.2) m')) = C.evalChange C' κ (ofAdd m') := by
  obtain ⟨y, hy, hyC⟩ := C.action b hb (C.eval.symm κ)
  obtain ⟨y', hy', hyC'⟩ := C'.action b hb (C.eval.symm κ)
  have hyy : y' = y := Subtype.ext (hy'.trans hy.symm)
  have hκ₁ : C.eval y = κ₁ := by
    refine MonoidHom.ext fun x => ?_
    have hm : C.ρ (p b.2) (C.ρ (p b.2)⁻¹ x.toAdd) = x.toAdd := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have e₁ := hyC (C.ρ (p b.2)⁻¹ x.toAdd)
    have e₂ := h (C.ρ (p b.2)⁻¹ x.toAdd)
    rw [hm, MulEquiv.apply_symm_apply, ofAdd_toAdd] at e₁
    rw [hm, ofAdd_toAdd] at e₂
    exact e₁.trans e₂.symm
  have hs : C.eval.symm κ₁ = y := by rw [← hκ₁, MulEquiv.symm_apply_apply]
  rw [evalChange_apply, evalChange_apply, hs, ← hyy]
  exact hyC' m'

variable {C C'}

theorem evalChange_mem_fixedDual (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ)
    {κ : Multiplicative C.M →* ℂˣ} (hκ : κ ∈ fixedDual C.ρ) :
    C.evalChange C' κ ∈ fixedDual C'.ρ := by
  intro σ m'
  obtain ⟨b, hb, rfl⟩ := hl σ
  exact C.evalChange_action C' hb κ κ (fun m => hκ _ m) m'

variable (C C')

private theorem continuous_eval_symm :
    Continuous (fun κ : fixedDual C.ρ => C.eval.symm κ.val) := by
  apply C.inducing.continuous_iff.mpr
  refine continuous_pi fun m => ?_
  change Continuous (fun κ : fixedDual C.ρ => C.eval (C.eval.symm κ.val) (ofAdd m))
  simp only [MulEquiv.apply_symm_apply]
  exact (continuous_apply m).comp (show Continuous (coordinates C.ρ) from continuous_induced_dom)

/-- The map induced on fixed points by the change of coordinates. -/
def fixedChange (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    fixedDual C.ρ →* fixedDual C'.ρ where
  toFun κ := ⟨C.evalChange C' κ.val, evalChange_mem_fixedDual hl κ.property⟩
  map_one' := Subtype.ext (map_one (C.evalChange C'))
  map_mul' κ η := Subtype.ext (map_mul (C.evalChange C') κ.val η.val)

private theorem continuous_fixedChange (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    Continuous (C.fixedChange C' hl) := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun m' => ?_
  change Continuous (fun κ : fixedDual C.ρ => C'.eval (C.eval.symm κ.val) (ofAdd m'))
  exact (continuous_apply m').comp (C'.inducing.continuous.comp (continuous_eval_symm C))

/-- The two fixed groups of the dual centre are isomorphic as topological groups. -/
def fixedHomeo (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    fixedDual C.ρ ≃ₜ* fixedDual C'.ρ where
  toFun := C.fixedChange C' hl
  invFun := C'.fixedChange C hl
  left_inv κ := Subtype.ext (C.evalChange_evalChange C' κ.val)
  right_inv κ := Subtype.ext (C'.evalChange_evalChange C κ.val)
  map_mul' := map_mul (C.fixedChange C' hl)
  continuous_toFun := continuous_fixedChange C C' hl
  continuous_invFun := continuous_fixedChange C' C hl

private theorem map_connected {U V : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] (e : U ≃ₜ* V) :
    (Subgroup.connectedComponentOfOne U).map (e.toMulEquiv : U →* V) =
      Subgroup.connectedComponentOfOne V := by
  have hf := (show Continuous e from e.continuous).mapsTo_connectedComponent 1
  have hb := (show Continuous e.symm from e.symm.continuous).mapsTo_connectedComponent 1
  rw [map_one] at hf hb
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hf hx
  · intro y hy
    exact ⟨e.symm y, hb hy, e.apply_symm_apply y⟩

/-- Two centre models of the same centre have component groups of the same order. -/
theorem card_components_eq (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    Nat.card (Components C.ρ) = Nat.card (Components C'.ρ) := by
  rw [← Subgroup.index_eq_card, ← Subgroup.index_eq_card,
    ← map_connected (C.fixedHomeo C' hl), Subgroup.index_map_equiv]

/-- The change of coordinates on additive characters. -/
def charChange : (C.M →ₗ[ℤ] Additive ℂˣ) ≃ₗ[ℤ] (C'.M →ₗ[ℤ] Additive ℂˣ) :=
  AddEquiv.toIntLinearEquiv
    { toFun := fun f => (MonoidHom.toAdditiveRight
        (C.evalChange C' (AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom))).toIntLinearMap
      invFun := fun g => (MonoidHom.toAdditiveRight
        (C'.evalChange C (AddMonoidHom.toMultiplicativeLeft g.toAddMonoidHom))).toIntLinearMap
      left_inv := fun f => by
        apply LinearMap.ext
        intro m
        change Additive.ofMul (C'.evalChange C (C.evalChange C'
          (AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom)) (ofAdd m)) = f m
        rw [evalChange_evalChange]
        rfl
      right_inv := fun g => by
        apply LinearMap.ext
        intro m
        change Additive.ofMul (C.evalChange C' (C'.evalChange C
          (AddMonoidHom.toMultiplicativeLeft g.toAddMonoidHom)) (ofAdd m)) = g m
        rw [evalChange_evalChange]
        rfl
      map_add' := fun f g => by
        have h : AddMonoidHom.toMultiplicativeLeft (f + g).toAddMonoidHom =
            AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom *
              AddMonoidHom.toMultiplicativeLeft g.toAddMonoidHom := rfl
        apply LinearMap.ext
        intro m
        change Additive.ofMul (C.evalChange C'
          (AddMonoidHom.toMultiplicativeLeft (f + g).toAddMonoidHom) (ofAdd m)) = _
        rw [h, map_mul]
        rfl }

theorem charChange_apply (f : C.M →ₗ[ℤ] Additive ℂˣ) (m : C'.M) :
    C.charChange C' f m = Additive.ofMul
      (C.evalChange C' (AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom) (ofAdd m)) := rfl

/-- The change of coordinates is an isomorphism of the representations on complex points. -/
def centreRepIso (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    centreRep C.ρ ≅ centreRep C'.ρ :=
  Rep.mkIso (Representation.Equiv.mk (C.charChange C') fun σ => by
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro m'
    obtain ⟨b, hb, hσ⟩ := hl σ
    let κ := AddMonoidHom.toMultiplicativeLeft f.toAddMonoidHom
    let κ₁ := AddMonoidHom.toMultiplicativeLeft
      ((Representation.linHom C.ρ
        (Representation.trivial ℤ Gal(AlgebraicClosure F/F) (Additive ℂˣ)) σ f).toAddMonoidHom)
    have h : ∀ m, κ₁ (ofAdd (C.ρ (p b.2) m)) = κ (ofAdd m) := by
      intro m
      change Additive.toMul (f (C.ρ σ⁻¹ (C.ρ (p b.2) m))) = Additive.toMul (f m)
      rw [hσ, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    have hm : C'.ρ (p b.2) (C'.ρ σ⁻¹ m') = m' := by
      rw [hσ, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have key := C.evalChange_action C' hb κ κ₁ h (C'.ρ σ⁻¹ m')
    rw [hm] at key
    change Additive.ofMul (C.evalChange C' κ₁ (ofAdd m')) =
      Additive.ofMul (C.evalChange C' κ (ofAdd (C'.ρ σ⁻¹ m')))
    rw [key])

variable [NumberField F]

/-- Two centre models of the same centre have localization kernels of the same order. -/
theorem kernelOrder_eq (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) :
    C.kernelOrder = C'.kernelOrder := by
  unfold kernelOrder kerOne
  let _ := centreRep_smooth C.ρ C.smooth
  let _ := centreRep_smooth C'.ρ C'.smooth
  exact card_absoluteSha_congr (C.centreRepIso C' hl)

/-- The relative Tamagawa factor depends only on the centre and on the subgroup acting on it,
when every element of the absolute Galois group is the image of an element of that subgroup. -/
theorem tau_eq (hl : ∀ σ : Gal(AlgebraicClosure F/F), ∃ b ∈ B, p b.2 = σ) : C.tau = C'.tau := by
  have h₁ := C.card_components_eq C' hl
  have h₂ := C.kernelOrder_eq C' hl
  unfold kernelOrder at h₂
  unfold tau tauOne
  rw [h₁, h₂]

/-- The relative Tamagawa factor of a centre model is positive. -/
theorem tau_pos : 0 < C.tau := Elliptic.tauOne_pos C.ρ C.smooth

end CentreModel

end Langlands.Stabilization.Coefficient
