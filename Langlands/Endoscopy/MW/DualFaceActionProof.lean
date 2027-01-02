import Langlands.Endoscopy.MW.DualFaceAction
import Langlands.Endoscopy.MW.TorusPinningProof
import Langlands.Endoscopy.Nonstandard.TripleLeviProof
import Langlands.GroupScheme.Reductive.RootDatumWeylLift
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # The pinned action on the matrix centralizer of a dual cocharacter -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Endoscopy.MW
open Weighted Nonstandard Ngo Parameter LocalDuality

namespace DualFaceAction

local notation "𝕊" => Spec (CommRingCat.of ℂ)
local notation "𝕌₀" => Over.mk (𝟙 𝕊)

variable {G Z : GroupScheme 𝕊} {n : ℕ} [IsAffineHom G.X.hom]
  (ρ : MatrixRepresentation G (Fin n))

omit [IsAffineHom G.X.hom] in
private theorem normalizes {g : ComplexGL n} {b : CategoryTheory.Aut G}
    (hg : Implements ρ g b) : g ∈ Subgroup.normalizer ρ.rationalMatrix.range := by
  rw [Subgroup.mem_normalizer_iff]
  intro y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨_, hg z⟩
  · rintro ⟨z, hz⟩
    refine ⟨z ≫ b.asIso.inv.hom.hom, ?_⟩
    have he := hg (z ≫ b.asIso.inv.hom.hom)
    rw [Category.assoc, ← Grp.comp_hom_hom, b.asIso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id, hz] at he
    exact (mul_left_cancel (mul_right_cancel he)).symm

section Centralizer

variable [Mono ρ.hom.hom] (i : (Gm 𝕊).toGrp ⟶ G)

/-- The cocharacter need not be a closed embedding. -/
private theorem detect (x : 𝕌₀ ⟶ G.X) :
    x ∈ (torusCentralizer i).carrier 𝕌₀ ↔
      ρ.rationalMatrix x ∈ Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix) := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h
    rintro _ ⟨t, rfl⟩
    have e := (h 𝕌₀ (𝟙 _) t).symm.eq
    rw [Category.id_comp] at e
    rw [MatrixRepresentation.rationalMatrix_restrict, ← map_mul, ← map_mul, e]
  · intro h
    have : Smooth (Gm 𝕊).X.hom := isSplitTorus_gm.smooth
    have : IsReduced (Gm 𝕊).X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ (Gm 𝕊).X.hom
    rw [mem_torusCentralizer_base_iff]
    apply Grp.hom_ext
    apply hom_ext_rationalPoints
    intro t
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
    change x * (t ≫ i.hom.hom) * x⁻¹ = t ≫ i.hom.hom
    apply mul_inv_eq_iff_eq_mul.mpr
    apply ρ.rationalMatrix_injective
    rw [map_mul, map_mul]
    have e := h _ ⟨t, rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict] at e
    exact e.symm

theorem range_eq {j : Z ⟶ G} (hj : (Dynamic.centralizer i).IsRepresentedBy j) :
    (ρ.restrict j).rationalMatrix.range = ρ.rationalMatrix.range ⊓
      Subgroup.centralizer (Set.range (ρ.restrict i).rationalMatrix) := by
  rw [← torusCentralizer_gm_eq_dynamicCentralizer] at hj
  ext y
  constructor
  · rintro ⟨z, rfl⟩
    rw [MatrixRepresentation.rationalMatrix_restrict]
    refine ⟨⟨_, rfl⟩, (detect ρ i _).mp ?_⟩
    rw [← hj.2]
    exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    have h := (detect ρ i x).mpr hx
    rw [← hj.2] at h
    obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp h
    exact ⟨z, MatrixRepresentation.rationalMatrix_restrict ρ j z⟩

end Centralizer

private theorem fixed_lattice (D : BasedDatum.{0,0,0}) (x : D.Y) (e : D.X ≃+ D.X)
    (h : ∀ y, D.datum.toLinearMap (e.symm y) x = D.datum.toLinearMap y x) :
    cocharEquiv ℂ D.datum x ≫ (torusAut ℂ e).inv = cocharEquiv ℂ D.datum x := by
  obtain ⟨z, hz⟩ := (cocharEquiv ℂ D.datum).surjective
    (cocharEquiv ℂ D.datum x ≫ (torusAut ℂ e).inv)
  rw [← hz]
  apply congrArg (cocharEquiv ℂ D.datum)
  apply D.datum.flip.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change D.datum.toLinearMap y z = D.datum.toLinearMap y x
  rw [← latticePairing_charOf_cocharEquiv ℂ D.datum, hz, ← latticePairing_comp_left,
    torusAut_inv_comp_charOf, latticePairing_charOf_cocharEquiv, h]

theorem fixes (D : BasedDatum.{0,0,0}) (a : basedAutomorphisms D.datum D.base)
    (x : D.X) (hx : a.val.weightEquiv x = x) :
    dualCocharacter D x ≫ (dualPinnedAction D a).asIso.hom = dualCocharacter D x := by
  let b := flipBased D.datum D.base a
  let τ := torusAut ℂ b.val.weightEquiv.toAddEquiv
  have ht : cocharEquiv ℂ D.datum.flip x ≫ τ.inv = cocharEquiv ℂ D.datum.flip x := by
    apply fixed_lattice (dualDatum D) x b.val.weightEquiv.toAddEquiv
    intro y
    have h := RootPairing.Equiv.toLinearMap_weightEquiv a.val x y
    rw [hx] at h
    change D.datum.toLinearMap x (b.val.weightEquiv.symm y) = D.datum.toLinearMap x y
    have e : b.val.weightEquiv.symm y = a.val.coweightEquiv y := by
      apply b.val.weightEquiv.injective
      rw [LinearEquiv.apply_symm_apply]
      change y = (flipAut D.datum a.val).weightEquiv _
      rw [flipAut_weight, LinearEquiv.symm_apply_apply]
    rw [e]
    exact h.symm
  unfold dualCocharacter
  rw [Category.assoc, show dualTorusInclusion D ≫ (dualPinnedAction D a).asIso.hom =
    CommGroupScheme.groupHom τ.inv ≫ dualTorusInclusion D from
      splitOuterAction_square (dualDatum D) ℂ b, ← Category.assoc]
  change CommGroupScheme.groupHom (cocharEquiv ℂ D.datum.flip x ≫ τ.inv) ≫
    dualTorusInclusion D = _
  rw [ht]

private theorem equivariant {F K : Type} [Field F] [Field K] [Algebra F K]
    {p r : DiagramPinned F K} {ν : p.datum.Y} (f : DiagramStandardFace p r ν)
    (σ : Gal(K/F)) (t : DualTorus r.datum) :
    dualAction p.datum (pinningStar p.pin σ).val
      (t.comp f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative) =
    (dualAction r.datum (pinningStar r.pin σ).val t).comp
      f.push.symm.toAddEquiv.toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro y
  let z := Multiplicative.toAdd y
  change t (Multiplicative.ofAdd (f.push.symm ((pinningStar p.pin σ).val.coweightEquiv z))) =
    t (Multiplicative.ofAdd ((pinningStar r.pin σ).val.coweightEquiv (f.push.symm z)))
  congr 2
  apply (pinningStar r.pin σ).val.coweightEquiv.symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply f.push.injective
  rw [TripleLeviProof.face_coweight_int, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]

end DualFaceAction

open DualFaceAction

/-- A lift fixing the defining cocharacter can be corrected inside the dual Levi. -/
theorem dualFaceAction : DualFaceActionStatement := by
  intro F K _ _ _ p r ν f x j hj hc ht n R hR S A
  have : IsClosedImmersion R.hom.hom.left := hR
  have : Mono R.hom.hom := Over.mono_of_mono_left _
  have hS : IsClosedSubgroup S := hj.comp hR
  have he : S.rationalMatrix.range = R.rationalMatrix.range ⊓ Subgroup.centralizer A :=
    range_eq R _ hc
  refine ⟨hS, he, ?_⟩
  intro σ hx g hg
  have hcent : g ∈ Subgroup.centralizer A := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨t, rfl⟩
    let i := dualCocharacter p.datum x
    have h := hg (t ≫ i.hom.hom)
    rw [Category.assoc, ← Grp.comp_hom_hom, fixes _ _ _ hx] at h
    rw [MatrixRepresentation.rationalMatrix_restrict]
    exact (mul_inv_eq_iff_eq_mul.mp h.symm).symm
  have hn : g ∈ Subgroup.normalizer S.rationalMatrix.range := by
    rw [he, Subgroup.mem_normalizer_iff]
    intro u
    exact and_congr (Subgroup.mem_normalizer_iff.mp (normalizes R hg) u)
      (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer hcent) u)
  refine ⟨hcent, torusPinning r.datum S hS g hn (pinningStar r.pin σ) ?_⟩
  intro t
  dsimp only [S]
  rw [MatrixRepresentation.rationalMatrix_restrict, MatrixRepresentation.rationalMatrix_restrict,
    ht, ht, ← hg]
  apply congrArg R.rationalMatrix
  exact (dualPointAction_section _ _ _).trans (congrArg (dualSection p.datum)
    (equivariant f σ t))

end Langlands.Endoscopy.MW
