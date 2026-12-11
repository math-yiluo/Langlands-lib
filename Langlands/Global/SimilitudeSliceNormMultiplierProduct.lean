import Langlands.Global.SimilitudeSliceNormMultiplierComponents

/-! # Product images and kernels of the slice norm-multiplier maps -/

noncomputable section

open Function Langlands.Global
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)
  (hσ : σ.IsSecondKind)

local notation "Af" => FiniteAdeles ℚ
local notation "T" R:max => AlgebraInvolution.rationalNormMultiplierTarget σ hσ R
local notation "N" => AlgebraInvolution.rationalNormMultiplierNormOne σ hσ
local notation "pI" => MonoidHom.comp (rationalNormMultiplierMap σ hσ ℝ)
  (Subgroup.subtype (realSlice σ))
local notation "coord" => AlgebraInvolution.rationalNormMultiplierAdelicProductEquiv σ hσ
local notation "f" => AlgebraInvolution.rationalNormMultiplierSliceMap b σ hσ

/-- The norm-multiplier map with the finite adelic point group as domain. -/
abbrev rationalFiniteNormMultiplierMap : σ.FiniteAdelicPoints →* T Af :=
  σ.rationalNormMultiplierMap hσ Af

local notation "pF" => rationalFiniteNormMultiplierMap σ hσ

private def normMultiplierSliceCorrection (x : T ℝ × T Af) : T ℝ × T Af :=
  (σ.rationalNormMultiplierMap hσ ℝ
    (σ.realScalarPoint (finiteMultiplierNormOneScale x.2.val.2)) * x.1, x.2)

private theorem normMultiplierSliceCorrection_eq_one (x : T ℝ × T Af) :
    σ.normMultiplierSliceCorrection hσ x = 1 ↔ x = 1 := by
  have hI (hF : x.2 = 1) : (σ.normMultiplierSliceCorrection hσ x).1 = x.1 := by
    change σ.rationalNormMultiplierMap hσ ℝ
      (σ.realScalarPoint (finiteMultiplierNormOneScale x.2.val.2)) * x.1 = x.1
    rw [hF]
    change σ.rationalNormMultiplierMap hσ ℝ
      (σ.realScalarPoint (finiteMultiplierNormOneScale 1)) * x.1 = x.1
    simp only [finiteMultiplierNormOneScale_one, MonoidHom.map_one, one_mul]
  constructor
  · intro hx
    have hF : x.2 = 1 := congrArg Prod.snd hx
    exact Prod.ext ((hI hF).symm.trans (congrArg Prod.fst hx)) hF
  · rintro rfl
    exact Prod.ext (hI rfl) rfl

set_option maxHeartbeats 850000 in
private theorem rationalNormMultiplierSliceMap_corrected (g : σ.SlicePoints) :
    coord (f g).val = σ.normMultiplierSliceCorrection hσ (pI g.1, pF g.2) := by
  rw [σ.rationalNormMultiplierSliceMap_components b hσ]
  exact Prod.ext ((σ.rationalNormMultiplierMap hσ ℝ).map_mul _ _) rfl

variable (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "qI" => MonoidHom.comp (rationalTwistNormMultiplierMap σ hσ ℝ a ha)
  (Subgroup.subtype (realSlice (τ)))
local notation "f'" => AlgebraInvolution.rationalTwistNormMultiplierSliceMap b σ hσ a ha

/-- The twisted norm-multiplier map on the finite adelic point group. -/
abbrev rationalTwistFiniteNormMultiplierMap : (τ).FiniteAdelicPoints →* T Af :=
  σ.rationalTwistNormMultiplierMap hσ Af a ha

local notation "qF" => rationalTwistFiniteNormMultiplierMap σ hσ a ha

set_option maxHeartbeats 850000 in
private theorem rationalTwistNormMultiplierSliceMap_corrected (g : (τ).SlicePoints) :
    coord (f' g).val = σ.normMultiplierSliceCorrection hσ (qI g.1, qF g.2) := by
  have hscalar (r : ℝˣ) :
      σ.rationalTwistNormMultiplierMap hσ ℝ a ha ((τ).realScalarPoint r) =
        σ.rationalNormMultiplierMap hσ ℝ (σ.realScalarPoint r) :=
    (σ.rationalNormMultiplierMap_eq_twist_of_commute ℝ a ha hσ
      (σ.realScalarPoint r) ((τ).realScalarPoint r) rfl
      (Algebra.commutes (R := ℝ) (A := ℝ ⊗[ℚ] B) (r : ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] (a : B)))).symm
  let c := finiteMultiplierNormOneScale (Points.multiplier (τ) Af g.2)
  have hr := ((σ.rationalTwistNormMultiplierMap hσ ℝ a ha).map_mul
    ((τ).realScalarPoint c) g.1.val).trans
      (congrArg (fun y : T ℝ => y * qI g.1) (hscalar c))
  exact (σ.rationalTwistNormMultiplierSliceMap_components b hσ a ha g).trans
    (congrArg (fun y : T ℝ => (y, qF g.2)) hr)

set_option maxHeartbeats 850000 in
/-- Equality of the real and finite coefficient images gives equality of the
adelic slice images of the corresponding products. -/
theorem image_rationalNormMultiplierSliceMap_prod_eq
    (U : Set σ.realSlice) (V : Set σ.FiniteAdelicPoints)
    (U' : Set (τ).realSlice) (V' : Set (τ).FiniteAdelicPoints)
    (hI : pI '' U = qI '' U') (hF : pF '' V = qF '' V') :
    f '' (U ×ˢ V) = f' '' (U' ×ˢ V') := by
  let e (x : N) := coord x.val
  have he : Injective e := (coord).injective.comp Subtype.val_injective
  apply he.image_injective
  rw [Set.image_image, Set.image_image]
  calc
    _ = σ.normMultiplierSliceCorrection hσ '' ((pI '' U) ×ˢ (pF '' V)) := by
      rw [Set.prod_image_image_eq, Set.image_image]
      exact congrArg (fun g : σ.SlicePoints → T ℝ × T Af => g '' (U ×ˢ V))
        (funext (σ.rationalNormMultiplierSliceMap_corrected b hσ))
    _ = σ.normMultiplierSliceCorrection hσ '' ((qI '' U') ×ˢ (qF '' V')) := by rw [hI, hF]
    _ = _ := by
      rw [Set.prod_image_image_eq, Set.image_image]
      exact congrArg (fun g : (τ).SlicePoints → T ℝ × T Af => g '' (U' ×ˢ V'))
        (funext (σ.rationalTwistNormMultiplierSliceMap_corrected b hσ a ha)).symm

set_option maxHeartbeats 850000 in
private def sliceKernelProductEquiv (ρ : AlgebraInvolution ℚ B)
    (p : ρ.SlicePoints →* N) (pR : ρ.realSlice →* T ℝ) (pA : ρ.FiniteAdelicPoints →* T Af)
    (hp : ∀ g : ρ.SlicePoints, coord (p g).val =
      σ.normMultiplierSliceCorrection hσ (pR g.1, pA g.2)) :
    p.rangeRestrict.ker ≃ₜ* pR.ker × pA.ker := by
  have hm (g : ρ.SlicePoints) :
      g ∈ p.rangeRestrict.ker ↔ g.1 ∈ pR.ker ∧ g.2 ∈ pA.ker := by
    have he : Injective (fun y : N => coord y.val) :=
      (coord).injective.comp Subtype.val_injective
    have h1 : coord (1 : N).val = 1 := (coord).map_one
    rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker]
    calc
      p g = 1 ↔ σ.normMultiplierSliceCorrection hσ (pR g.1, pA g.2) = 1 :=
        ⟨fun h => (hp g).symm.trans
          ((congrArg (fun y : N => coord y.val) h).trans h1),
          fun h => he ((hp g).trans (h.trans h1.symm))⟩
      _ ↔ (pR g.1, pA g.2) = 1 := σ.normMultiplierSliceCorrection_eq_one hσ _
      _ ↔ _ := ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,
        fun h => Prod.ext h.1 h.2⟩
  refine
    { toFun := fun g => (⟨g.val.1, ((hm g.val).mp g.property).1⟩,
        ⟨g.val.2, ((hm g.val).mp g.property).2⟩)
      invFun := fun g => ⟨(g.1.val, g.2.val), (hm _).mpr ⟨g.1.property, g.2.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · exact ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  · exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _

set_option maxHeartbeats 850000 in
/-- In the original slice kernel the real and finite points separately lie in
their coefficient kernels. -/
def rationalNormMultiplierSliceKernelProductEquiv :
    (f).toMonoidHom.rangeRestrict.ker ≃ₜ* (pI).ker × (pF).ker :=
  σ.sliceKernelProductEquiv hσ σ (f).toMonoidHom pI pF
    (σ.rationalNormMultiplierSliceMap_corrected b hσ)

set_option maxHeartbeats 850000 in
/-- The product description for the kernel of the twisted slice map. -/
def rationalTwistNormMultiplierSliceKernelProductEquiv :
    (f').toMonoidHom.rangeRestrict.ker ≃ₜ* (qI).ker × (qF).ker :=
  σ.sliceKernelProductEquiv hσ τ (f').toMonoidHom qI qF
    (σ.rationalTwistNormMultiplierSliceMap_corrected b hσ a ha)

end Langlands.Shimura.AlgebraInvolution
