import Langlands.Endoscopy.Weighted.FacetRootsGradeProof
import Langlands.Endoscopy.Weighted.FacetSplitAutomorphisms
import Langlands.Endoscopy.Weighted.FacetTransportGradeCriterion
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Inertia on Lie coordinates of a geometric grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.GeometricGrading

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie RationalLie
open TransportGeneration

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {v : ToralPoint D ℚ} {t : Transport R k} {w : Words W} (Γ : GeometricGrading t v w)

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G
local instance affineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- The tame index given by the period of the grading. -/
def periodIndex : TameIndex (ringChar k) :=
  ⟨Γ.m, NeZero.pos _, fun h => Γ.unit ((ringChar.spec k Γ.m).mpr h)⟩

/-- There is an inertia element with component inverse to the grading root. -/
theorem exists_inertia_root : ∃ ξ : TameRoots kbar (ringChar k),
    ξ.component Γ.periodIndex = Γ.ζ⁻¹ := by
  obtain ⟨ξ, hp⟩ := exists_generator (k := k)
  have : NeZero Γ.periodIndex.val := Γ.nz
  obtain ⟨n, -, hn⟩ := (hp Γ.periodIndex).eq_pow_of_pow_eq_one Γ.primitive.pow_eq_one
  exact ⟨(ξ ^ n)⁻¹, by rw [component_inv, component_pow, hn]⟩

theorem autLie_order : (Γ.S.autLie Γ.θ) ^ Γ.m = 1 := by
  apply LinearMap.ext
  intro X
  rw [Module.End.pow_apply, ← Γ.S.autLie_pow, Γ.order, Γ.S.autLie_one]
  rfl

open _root_.Polynomial in
/-- The Lie action is semisimple since the period is a unit. -/
theorem autLie_semisimple : Module.End.IsSemisimple (Γ.S.autLie Γ.θ) := by
  have hm : (Γ.m : kbar) ≠ 0 := by
    simpa only [map_natCast] using ((_root_.map_ne_zero (algebraMap k kbar)).mpr Γ.unit)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (separable_X_pow_sub_C 1 hm one_ne_zero).squarefree
  rw [map_sub, map_pow, aeval_X, aeval_C, Γ.autLie_order, map_one, sub_self]

/-- An eigenvector of the differential of `θ` with eigenvalue `ζ^n` gives
an inertia-fixed tuple at depth `n / m`. -/
theorem mem_geometricGrade_of_eigen {n : ℤ} {d : ℚ} (hd : d * Γ.m = n)
    {z : Residues R k} (hz : Γ.S.autLie Γ.θ (Γ.S.expand z) = Γ.ζ ^ n • Γ.S.expand z) :
    z ∈ t.geometricGrade v d := by
  apply (Γ.grade d n hd z).mp
  apply (rootsGrade Γ.primitive Γ.θ Γ.order n _).mpr
  apply (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  exact hz

/-- An inertia element with period component `ζ⁻ᶜ` acts on the split Lie
coordinates by the differential of `θᶜ`. -/
theorem autLie_pow_expand (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    {ξ : TameRoots kbar (ringChar k)} {c : ℕ} (hξ : ξ.component Γ.periodIndex = (Γ.ζ ^ c)⁻¹)
    (z : Residues R k) : Γ.S.autLie (Γ.θ ^ c) (Γ.S.expand z) =
      Γ.S.expand (t.act v ⟨1, ξ⟩ z) := by
  let f : Module.End kbar _ := Γ.S.autLie Γ.θ
  let g := Γ.S.expand.toLinearMap ∘ₗ (t.actLinear v ⟨1, ξ⟩) ∘ₗ Γ.S.expand.symm.toLinearMap
  have : Module.Finite kbar (Additive (lieKernel Γ.S.G kbar)) := Module.Finite.equiv Γ.S.expand
  suffices h : ⊤ ≤ (f ^ c).eqLocus g by
    have he := LinearMap.mem_eqLocus.mp (h (show Γ.S.expand z ∈ ⊤ from Submodule.mem_top))
    rw [Γ.S.autLie_pow, ← Module.End.pow_apply]
    simpa only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Transport.actLinear_apply] using he
  rw [← Γ.autLie_semisimple.iSup_eigenspace_eq_top]
  refine iSup_le fun b X hX => LinearMap.mem_eqLocus.mpr ?_
  by_cases h0 : X = 0
  · rw [h0, map_zero, map_zero]
  have heig : f.HasEigenvector b X := ⟨hX, h0⟩
  have hb : b ^ Γ.m = 1 := by
    apply smul_left_injective kbar h0
    change b ^ Γ.m • X = (1 : kbar) • X
    rw [← heig.pow_apply, show f ^ Γ.m = 1 from Γ.autLie_order, one_smul]
    rfl
  obtain ⟨n, -, rfl⟩ := Γ.primitive.eq_pow_of_pow_eq_one hb
  rw [heig.pow_apply]
  obtain ⟨y, rfl⟩ := Γ.S.expand.surjective X
  let d : ℚ := (n : ℚ) / Γ.m
  have hd : d * Γ.m = (n : ℤ) := by
    rw [Int.cast_natCast]
    exact div_mul_cancel₀ _ (by exact_mod_cast (NeZero.ne Γ.m))
  have ht : ¬ ringChar k ∣ d.den := fun h => Γ.periodIndex.property.2
    (h.trans (den_dvd_of_mul_eq hd).1)
  have hy := Γ.mem_geometricGrade_of_eigen hd (z := y) (by
    rw [zpow_natCast]; exact heig.apply_eq_smul)
  have H := (Transport.mem_geometricGrade_iff_smul_act htame ht y).mp hy ⟨1, ξ⟩ rfl
  rw [multiplier_of_mul_eq _ Γ.periodIndex hd, zpow_natCast] at H
  change (ξ.component Γ.periodIndex) ^ n • t.act v ⟨1, ξ⟩ y = y at H
  rw [hξ, inv_pow, ← pow_mul, Nat.mul_comm c n, pow_mul] at H
  simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    Transport.actLinear_apply, ← map_smul]
  exact congrArg Γ.S.expand ((inv_smul_eq_iff₀ (pow_ne_zero _ (pow_ne_zero _
    (Γ.primitive.ne_zero (NeZero.ne _))))).mp H).symm

end Langlands.Endoscopy.Weighted.Facet.GeometricGrading
