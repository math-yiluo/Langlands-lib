import Langlands.Stabilization.Local.WeightedPadic.ProjectedChambers
import Langlands.Endoscopy.Weighted.TwistedRootDatumProof

/-! # Integral cocharacters in every face of a projected apartment -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe b
variable {F : Type} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {B : Type b} [NormedAddCommGroup B] [InnerProductSpace ℝ B]

/-- The additive subgroup of a flat mapping to integral cocharacters. -/
def integralDirections (a : Submodule ℝ B) (f : B →ₗ[ℝ] V T) : AddSubgroup a where
  carrier := {x | ∃ ξ : cocharacterLattice T, f x.val = (1 : ℝ) ⊗ₜ[ℤ] ξ}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨ξ, hξ⟩ ⟨ψ, hψ⟩
    exact ⟨ξ + ψ, by rw [Submodule.coe_add, map_add, hξ, hψ, tmul_add]⟩
  neg_mem' := by
    rintro x ⟨ξ, hξ⟩
    exact ⟨-ξ, by rw [Submodule.coe_neg, map_neg, hξ, tmul_neg]⟩

namespace ProjectedChambers
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X M : SourceSpace F} [FiniteDimensional ℝ B] {L : SourceLevi X M} {R : Finset B}
  {a : Submodule ℝ B} {D : ChamberFrame L R a} {i : T.toGrp ⟶ X.G} {t : T.toGrp ⟶ M.G}
  {σ : T ≅ T} {d : ℕ} {f : B →ₗ[ℝ] V T} {P : FixedCentralProjection t M.α σ d}
  (C : ProjectedChambers D i t f P)

include C

theorem fixed_central (z : a) : f z.val ∈ relativeCentralDirections t ∧
    cocharacterRealCongr σ (f z.val) = f z.val := by
  have hs : Submodule.span ℝ (Set.range D.height) = ⊤ := D.spans
  have hz : z ∈ Submodule.span ℝ (Set.range D.height) := by rw [hs]; trivial
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    rw [C.height, FixedCentralProjection.height]
    exact ⟨P.central _, P.fixed _⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [Submodule.coe_add, map_add, map_add, hx.2, hy.2]
    exact ⟨(relativeCentralDirections t).add_mem hx.1 hy.1, rfl⟩
  | smul r x _ hx =>
    rw [Submodule.coe_smul_of_tower, map_smul, map_smul, hx.2]
    exact ⟨(relativeCentralDirections t).smul_mem r hx.1, rfl⟩

/-- The integral directions span the entire Levi flat since they contain a
nonzero rescaling of each projected height. -/
theorem span_integralDirections : Submodule.span ℝ (integralDirections a f : Set a) = ⊤ := by
  apply top_unique
  have hs : Submodule.span ℝ (Set.range D.height) = ⊤ := D.spans
  rw [← hs, Submodule.span_le]
  rintro _ ⟨m, rfl⟩
  obtain ⟨k, ξ, hk, he⟩ := P.integral_ray M.D.reductive C.leviMaximal C.positive m
  let c := Real.log (LocalField.residueCardinality F : ℝ)
  have hc : 0 < c := Real.log_pos (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  apply (Submodule.smul_mem_iff _ (show (k : ℝ) ≠ 0 by exact_mod_cast hk.ne')).mp
  apply (Submodule.smul_mem_iff _ (inv_ne_zero hc.ne')).mp
  apply Submodule.subset_span
  refine ⟨ξ, ?_⟩
  rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, map_smul, map_smul,
    C.height, ← he, smul_tmul', smul_eq_mul, inv_mul_cancel₀ hc.ne']

/-- Each face has an integral representative in the flat. Simultaneously,
its cocharacter is central in the Levi, fixed under the torus action and
under the Levi twist, and realizes the required ambient positive set. -/
theorem face {S : Finset B} (hS : S ∈ faces R a) :
    ∃ (z : a) (ζ : cocharacterLattice T), f z.val = (1 : ℝ) ⊗ₜ[ℤ] ζ ∧ posSet R z.val = S ∧
      IsCentral (CommGroupScheme.groupHom ζ ≫ t) ∧ ζ ≫ σ.hom = ζ ∧
      (CommGroupScheme.groupHom ζ ≫ t) ≫ M.α.hom = CommGroupScheme.groupHom ζ ≫ t ∧
      RealizesRootSet i f S ζ := by
  obtain ⟨q, hq, rfl⟩ := mem_faces_iff.mp hS
  have hint : ∀ β ∈ R.image (restrictedRoot a), ∀ z ∈ integralDirections a f,
      ∃ n : ℤ, ⟪β, z⟫ = n := by
    intro β hβ z hz
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ
    obtain ⟨χ, _, rfl⟩ := (C.image α).mp hα
    obtain ⟨ξ, hξ⟩ := hz
    exact ⟨latticePairing T χ ξ, by rw [inner_restrictedRoot_subtype, inner_apartmentRoot,
      hξ, eval_tmul, one_mul]⟩
  obtain ⟨z, ⟨ζ, hz⟩, he⟩ := Endoscopy.Weighted.exists_mem_posSet_eq _ _ hint
    (h := (⟨q, hq⟩ : a)) (by rw [C.span_integralDirections]; trivial)
  have hpos : posSet R z.val = posSet R q := by
    apply Finset.filter_congr
    intro α hα
    have hmem := Finset.mem_image_of_mem (restrictedRoot a) hα
    have h := Finset.ext_iff.mp he (restrictedRoot a α)
    rwa [mem_posSet, mem_posSet, and_iff_right hmem, and_iff_right hmem,
      inner_restrictedRoot_subtype, inner_restrictedRoot_subtype] at h
  have hzc := C.fixed_central z
  rw [hz] at hzc
  obtain ⟨g, hg⟩ := C.correction
  obtain ⟨hc, hf⟩ := central_fixed_of_tmul M.D.reductive C.leviMaximal hg one_ne_zero hzc.1 hzc.2
  refine ⟨z, ζ, hz, hpos, hc, ?_, hf, ?_⟩
  · let := C.leviMaximal.isSplitSubtorus.mono
    apply Endoscopy.Weighted.TwistedRootDatum.cocharacter_cancel t
    change CommGroupScheme.groupHom ζ ≫ CommGroupScheme.groupHom σ.hom ≫ t = _
    rw [← hg, ← Category.assoc, ← Category.assoc, hf, hc.comp_innerIso_hom]
  · intro χ hχ
    have hχ' : apartmentRoot f χ ∈ R := (C.image _).mpr ⟨χ, hχ, rfl⟩
    rw [← hpos, mem_posSet, and_iff_right hχ', inner_apartmentRoot, hz, eval_tmul,
      one_mul, Int.cast_pos]

end ProjectedChambers
end Langlands.Stabilization.Local.WeightedPadic
