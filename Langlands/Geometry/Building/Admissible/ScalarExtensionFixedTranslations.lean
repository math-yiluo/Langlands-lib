import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.QuasiSplitApartmentShifts

/-! # Translations between fixed points of a split apartment -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k ℓ
local notation "T_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "S_ℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) S

/-- In the split-source case, the translation direction of scalar extension is the
real cocharacter base-change map followed by inclusion into the extended torus. -/
theorem scalarExtensionDirection_eq_descentCocharacterMap (s : S ⟶ T)
    (hS : IsSplitTorus S.toGrp) :
    scalarExtensionDirection ℓ s = descentCocharacterMap k ℓ s hS := by
  apply LinearMap.ext
  intro w
  induction w using TensorProduct.inductionOn with
  | tmul r ξ =>
    rw [descentCocharacterMap_tmul, ← cocharacterLattice.baseChange_comp]
    rfl
  | add v w hv hw => rw [map_add, map_add, hv, hw]

/-- Evaluation on a scalar-extended vector by a character restricting to `m` times a
base character is `m` times evaluation by that base character. -/
theorem eval_scalarExtensionDirection_of_restrict (s : S ⟶ T)
    (hS : IsSplitTorus S.toGrp) (a : characterLattice S) (χ : characterLattice T_ℓ) (m : ℕ)
    (hχ : (CommGroupScheme.baseChange b).map s ≫ χ =
      m • characterLattice.baseChange b S a) (w : V S) :
    eval T_ℓ χ (scalarExtensionDirection ℓ s w) = (m : ℝ) * eval S a w := by
  rw [scalarExtensionDirection_eq_descentCocharacterMap s hS, eval_descentCocharacterMap,
    hχ, eval_nsmul_char, eval_splitCocharacterBaseChange]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (t : T.toGrp ⟶ G)

local notation "G_ℓ" => baseChanged k ℓ G
local notation "t_ℓ" => CategoryTheory.Functor.map (GroupScheme.baseChange b) t

private instance fixedTranslationAffine : IsAffineHom (G_ℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

/-- The displacement between two coefficient-fixed points of the same apartment is represented
by a real cocharacter of the largest split subtorus of the descended torus. -/
theorem KPApartmentData.exists_fixed_translation [FiniteDimensional k ℓ] [IsGalois k ℓ]
    [IsAffineHom T.X.hom]
    [Mono (CategoryTheory.Functor.map
      (GroupScheme.baseChange (algebraBaseMap k ℓ)) t).hom.hom.left]
    (s : S ⟶ T) (hS : IsSplitTorus S.toGrp)
    (hs : IsLargestSplitSubtorus (CommGroupScheme.groupHom s)) {ω : ℓˣ → ℝ}
    (D : KPApartmentData (S := T_ℓ) t_ℓ ω) (x y : D.Apartment)
    (hx : ∀ σ : ℓ ≃ₐ[k] ℓ, RootFunctionFamily.galoisAction k ℓ T G σ x.val = x.val)
    (hy : ∀ σ : ℓ ≃ₐ[k] ℓ, RootFunctionFamily.galoisAction k ℓ T G σ y.val = y.val) :
    ∃ v : V S, scalarExtensionDirection ℓ s v +ᵥ x.val = y.val := by
  classical
  let : Fintype (ℓ ≃ₐ[k] ℓ) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := D.equipollent_of_mem x.mem y.mem
  have hann (σ : ℓ ≃ₐ[k] ℓ) :
      galoisCocharacterAction k ℓ T σ w - w ∈ rootAnnihilator (S := T_ℓ) t_ℓ := by
    have h := congrArg (RootFunctionFamily.galoisAction k ℓ T G σ) hw.symm
    rw [RootFunctionFamily.galoisAction_vadd, hx σ, hy σ, hw] at h
    exact x.isValuation.vadd_eq_vadd_iff.1 h
  obtain ⟨v, hv⟩ := exists_descentCocharacterMap_eq k ℓ s hS hs
    (linearAverage (galoisCocharacterAction k ℓ T) w)
    (linearAverage_fixed (galoisCocharacterAction k ℓ T) w)
  refine ⟨v, ?_⟩
  rw [scalarExtensionDirection_eq_descentCocharacterMap s hS, hv]
  exact (x.isValuation.vadd_eq_vadd_iff.2
    (linearAverage_sub_mem (galoisCocharacterAction k ℓ T) _ w hann)).trans hw.symm

end Langlands.Geometry.Building
