import Langlands.AlgebraicGeometry.AffineCechDeRhamInfinitesimalMorphism

/-! # Agreement of corrected and ordinary degree-one pullbacks -/

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]
  (I : Ideal R) (hI : I * I = ⊥)
  (γ : X ⟶ Y) (hγ : γ ≫ g = f) (β : U.I₀ → V.I₀)
  (hβ : ∀ i, coverOpens U i ≤ γ ⁻¹ᵁ coverOpens V (β i))

/-- The corrected pullback of the system of an actual morphism is its
ordinary pullback, for every square-zero ideal. -/
theorem ofMorphism_pullbackH1_eq_schemePullbackH1 :
    (LocalPullbacks.ofMorphism I γ hγ β hβ).pullbackH1 hI = schemePullbackH1 γ hγ β hβ := by
  let L := LocalPullbacks.ofMorphism I γ hγ β hβ
  let M := LocalPullbacks.ofMorphism (⊥ : Ideal R) γ hγ β hβ
  have hbot : (⊥ : Ideal R) * ⊥ = ⊥ := Ideal.bot_mul _
  change L.pullbackH1 hI = M.pullbackH1 hbot
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := (boundaries g V).mkQ_surjective x
  rw [LocalPullbacks.pullbackH1_mk, LocalPullbacks.pullbackH1_mk]
  apply congrArg ((boundaries f U).mkQ)
  apply Subtype.ext
  refine Prod.ext (funext fun τ => ?_) rfl
  change (L.cochainOne hI a.val).1 τ = (M.cochainOne hbot a.val).1 τ
  rw [LocalPullbacks.cochainOne_fst, LocalPullbacks.cochainOne_fst]
  let d := L.sections τ 0
  change d _ + RelativeForms.contractDifferenceOne d d hI (L.congruent τ 1 0) _ =
    d _ + RelativeForms.contractDifferenceOne d d hbot (M.congruent τ 1 0) _
  rw [RelativeForms.contractDifferenceOne_self, RelativeForms.contractDifferenceOne_self]

/-- If the reduced morphism has a global lift, its corrected pullback on the
thicker complexes is the ordinary pullback of that lift. -/
theorem reductionPullbackH1_eq_schemePullbackH1
    (m : quotientReduction f I ⟶ Y)
    (hm : m ≫ g = quotientReductionMap f I ≫ f)
    (hγ₀ : quotientReductionMap f I ≫ γ = m) :
    reductionPullbackH1 f I hI m hm β
        (fun i => hγ₀ ▸ (quotientReductionMap f I).preimage_mono (hβ i)) =
      schemePullbackH1 γ hγ β hβ := by
  subst m
  let r := quotientReductionMap f I
  let hβ₀ (i : U.I₀) : r ⁻¹ᵁ coverOpens U i ≤ (r ≫ γ) ⁻¹ᵁ coverOpens V (β i) :=
    r.preimage_mono (hβ i)
  let N := localPullbacksOfReduction f I hI (r ≫ γ) hm β hβ₀
  let G := LocalPullbacks.ofMorphism I γ hγ β hβ
  change N.pullbackH1 hI = _
  rw [← ofMorphism_pullbackH1_eq_schemePullbackH1 I hI γ hγ β hβ]
  apply N.pullbackH1_eq_of_congruent hI
  intro p τ i j a
  let W := inter (coverOpens U) τ
  let T := inter (coverOpens V) (β ∘ τ)
  let W₀ := r ⁻¹ᵁ W
  have e : W ≤ γ ⁻¹ᵁ T := Langlands.Cohomology.Cech.inter_le_preimage γ hβ τ
  rw [← (quotientReductionMap_appLE f I W (isAffineOpen_inter f U τ)).2,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  refine (localPullbacksOfReduction_reduce_sections f I hI (r ≫ γ) hm β hβ₀ τ i a
    (r.preimage_mono e)).trans ?_
  change ((r ≫ γ).appLE T W₀ _).hom a = (γ.appLE T W e ≫ r.appLE W W₀ le_rfl).hom a
  rw [Scheme.Hom.appLE_comp_appLE]

end Langlands.AlgebraicGeometry.AffineCechDeRham
