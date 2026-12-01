import Langlands.AlgebraicGeometry.AffineCechDeRhamReducedComposition
import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarH1
import Langlands.AlgebraicGeometry.AffineCechDeRhamSchemePullback

/-! # Specialization of corrected degree-one pullback -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)
open Langlands.Cohomology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  (I : Ideal R) (hI : I * I = ⊥)
  (a : quotientReduction f I ⟶ quotientReduction g I)
  (ha : a ≫ scalarStructure g (R ⧸ I) = scalarStructure f (R ⧸ I))
  (β : U.I₀ → V.I₀)
  (hβ : ∀ i, quotientReductionMap f I ⁻¹ᵁ coverOpens U i ≤
    (a ≫ quotientReductionMap g I) ⁻¹ᵁ coverOpens V (β i))

local notation "T" => R ⧸ I
local notation "U₀" => scalarAffineCover f T U
local notation "V₀" => scalarAffineCover g T V
local notation "f₀" => scalarStructure f T
local notation "g₀" => scalarStructure g T

include hβ in
/-- The choice of chart indices also gives compatible charts on the quotient schemes. -/
lemma quotientCovers_compatible (i : U.I₀) :
    coverOpens U₀ i ≤ a ⁻¹ᵁ coverOpens V₀ (β i) := by
  rw [coverOpens_scalarAffineCover, coverOpens_scalarAffineCover, ← Scheme.Hom.comp_preimage]
  exact hβ i

variable [Smooth g] [IsSeparated f]

omit [Smooth g] [IsSeparated f] in
include ha in
private lemma overThick : (a ≫ quotientReductionMap g I) ≫ g = quotientReductionMap f I ≫ f := by
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  change (a ≫ g₀) ≫ _ = _
  rw [ha]
  exact (pullback.condition (f := f) (g := quotientBaseMap I)).symm

private abbrev lifts : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β :=
  localPullbacksOfReduction f I hI (a ≫ quotientReductionMap g I) (overThick I a ha) β hβ

private abbrev quotientTuplePull {p : ℕ} (τ : Fin (p + 1) → U.I₀) :
    tupleSections g₀ V₀ (β ∘ τ) →ₐ[T] tupleSections f₀ U₀ τ :=
  tupleAlgHomOver (U := U₀) (V := V₀) a ha β (quotientCovers_compatible I a β hβ) τ

private abbrev ordinary : LocalPullbacks (f := f₀) (g := g₀) (U := U₀) (V := V₀)
    (⊥ : Ideal T) β :=
  LocalPullbacks.ofMorphism (U := U₀) (V := V₀) (⊥ : Ideal T) a ha β (quotientCovers_compatible I a β hβ)

include ha hβ hI in
private lemma quotientTupleMap_lifts {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i : Fin (p + 1)) :
    (quotientTuplePull I a ha β hβ τ).toRingHom.comp
      (scalarTupleMap g T V (β ∘ τ)) =
    (scalarTupleMap f T U τ).comp ((lifts I hI a ha β hβ).sections τ i).toRingHom := by
  let W := inter (coverOpens U) τ
  let Z := inter (coverOpens V) (β ∘ τ)
  let W' := inter (coverOpens U₀) τ
  let Z' := inter (coverOpens V₀) (β ∘ τ)
  let q := quotientReductionMap f I
  let r := quotientReductionMap g I
  have hW : W' ≤ q ⁻¹ᵁ W := (inter_scalarAffineCover f T U τ).le
  have hZ : Z' ≤ r ⁻¹ᵁ Z := (inter_scalarAffineCover g T V (β ∘ τ)).le
  have ea : W' ≤ a ⁻¹ᵁ Z' := Cech.inter_le_preimage a (quotientCovers_compatible I a β hβ) τ
  have e : q ⁻¹ᵁ W ≤ (a ≫ r) ⁻¹ᵁ Z := by
    intro x hx
    exact (Cech.mem_inter (β ∘ τ) _).2 fun j =>
      hβ (τ j) ((Cech.mem_inter τ _).1 hx j)
  ext c
  change (r.appLE Z Z' hZ ≫ a.appLE Z' W' ea).hom c =
    (q.appLE W W' hW).hom ((lifts I hI a ha β hβ).sections τ i c)
  have hq : q.appLE W (q ⁻¹ᵁ W) le_rfl ≫ (quotientReduction f I).presheaf.map (homOfLE hW).op =
      q.appLE W W' hW := by rw [Scheme.Hom.appLE_map]
  rw [Scheme.Hom.appLE_comp_appLE, ← hq]
  change ((a ≫ r).appLE Z W' _).hom c =
    ((quotientReduction f I).presheaf.map (homOfLE hW).op).hom
      ((q.appLE W (q ⁻¹ᵁ W) le_rfl).hom ((lifts I hI a ha β hβ).sections τ i c))
  rw [localPullbacksOfReduction_reduce_sections _ _ _ _ _ _ _ _ _ _ e]
  change ((a ≫ r).appLE Z W' _).hom c =
    ((a ≫ r).appLE Z (q ⁻¹ᵁ W) e ≫ (quotientReduction f I).presheaf.map (homOfLE hW).op).hom c
  rw [Scheme.Hom.appLE_map]

omit [IsSeparated f] in
private lemma scalarTupleMap_vanishes {p : ℕ} (τ : Fin (p + 1) → U.I₀)
    (x : tupleSections f U τ) (hx : x ∈ I.map (algebraMap R (tupleSections f U τ))) :
    scalarTupleMap f T U τ x = 0 := by
  have h : I.map (algebraMap R (tupleSections f U τ)) ≤ RingHom.ker (scalarTupleMap f T U τ) := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    change scalarTupleMap f T U τ (algebraMap R (tupleSections f U τ) y) = 0
    rw [scalarTupleMap_commutes, show algebraMap R T y = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hy,
      map_zero]
  exact h hx

set_option maxHeartbeats 2000000 in
private lemma scalarTotalOne_cochainOne (z : C1 g V) :
    scalarTotalOne f T U ((lifts I hI a ha β hβ).cochainOne hI z) =
    (ordinary I a ha β hβ).cochainOne
      (Ideal.bot_mul _) (scalarTotalOne g T V z) := by
  let L := lifts I hI a ha β hβ
  let a₀ {p : ℕ} (τ : Fin (p + 1) → U.I₀) :=
    quotientTuplePull I a ha β hβ (p := p) τ
  apply Prod.ext
  · funext τ
    rw [show (scalarTotalOne f T U (L.cochainOne hI z)).1 =
      scalarPullFunctions f T U 1 (L.cochainOne hI z).1 from rfl,
      scalarPullFunctions_apply, LocalPullbacks.cochainOne_fst, map_add]
    have hc := RelativeForms.contractDifferenceOne_mem (L.sections τ 1) (L.sections τ 0) hI
      (L.congruent τ 1 0) (restrictCochain (oneForms g) z.2 (β ∘ τ) (fun _ => 1))
    change scalarTupleMap f T U τ (L.sections τ 0 (z.1 (β ∘ τ))) +
        scalarTupleMap f T U τ (L.contraction hI τ 1 0 _) =
      a₀ τ (scalarTupleMap g T V (β ∘ τ) (z.1 (β ∘ τ))) +
        RelativeForms.contractDifferenceOne (a₀ τ) (a₀ τ) (Ideal.bot_mul _) _ _
    have hz := scalarTupleMap_vanishes (f := f) (U := U) I τ
      (L.contraction hI τ 1 0 (restrictCochain (oneForms g) z.2 (β ∘ τ) (fun _ => 1))) hc
    have hs (w) := RelativeForms.contractDifferenceOne_self (I := (⊥ : Ideal T)) (a₀ τ) (Ideal.bot_mul _) (by
      intro x
      rw [sub_self]
      exact Ideal.zero_mem _) w
    rw [hz, hs, add_zero, add_zero]
    exact (DFunLike.congr_fun (quotientTupleMap_lifts I hI a ha β hβ τ 0) _).symm
  · funext τ
    change RelativeForms.mapOneAcross (scalarTupleMap f T U τ) (scalarTupleMap_commutes f T U τ)
      (RelativeForms.mapOne (L.sections τ 0) (z.2 (β ∘ τ))) =
      RelativeForms.mapOne (a₀ τ) (RelativeForms.mapOneAcross (scalarTupleMap g T V (β ∘ τ))
        (scalarTupleMap_commutes g T V (β ∘ τ)) (z.2 (β ∘ τ)))
    exact (RelativeForms.mapOneAcross_natural _ (scalarTupleMap_commutes g T V (β ∘ τ)) _
      (scalarTupleMap_commutes f T U τ) (L.sections τ 0) (a₀ τ)
      (quotientTupleMap_lifts I hI a ha β hβ τ 0) _).symm

variable [Smooth f] [IsSeparated g] [Finite U.I₀] [Finite V.I₀]

/-- Reducing the corrected pullback gives the ordinary pullback of the prescribed
morphism between the quotient schemes, on the induced affine covers. -/
theorem scalarPullbackH1_reducedSchemePullbackH1 (z : H1 g V) :
    scalarPullbackH1 f T U (reducedSchemePullbackH1 I hI a ha β hβ z) =
    schemePullbackH1 (U := U₀) (V := V₀) a ha β (quotientCovers_compatible I a β hβ)
      (scalarPullbackH1 g T V z) := by
  obtain ⟨z, rfl⟩ := (boundaries g V).mkQ_surjective z
  let L := lifts I hI a ha β hβ
  let L₀ := ordinary I a ha β hβ
  change scalarPullbackH1 f T U (L.pullbackH1 hI ((boundaries g V).mkQ z)) =
    L₀.pullbackH1 (Ideal.bot_mul _) (scalarPullbackH1 g T V ((boundaries g V).mkQ z))
  rw [LocalPullbacks.pullbackH1_mk, scalarPullbackH1_class, scalarPullbackH1_class,
    LocalPullbacks.pullbackH1_mk]
  apply congrArg ((boundaries f₀ U₀).mkQ)
  exact Subtype.ext (scalarTotalOne_cochainOne I hI a ha β hβ z.val)

end Langlands.AlgebraicGeometry.AffineCechDeRham
