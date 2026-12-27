import Langlands.Endoscopy.Rigid.Reductive.ScDefect
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.Endoscopy.Rigid.TorusLevelSplitting
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Correcting a central lift of a cocenter cochain -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

set_option backward.isDefEq.respectTransparency false

section Group

variable {Γ A : Type*} [Group Γ] [Group A] [MulDistribMulAction Γ A]

/-- The correction needed for the defect of `b` to become `c`. -/
def defectCorrection (b : Γ → A) (c : Γ × Γ → A) (p : Γ × Γ) : A :=
  c p * (b p.1 * p.1 • b p.2 * (b (p.1 * p.2))⁻¹)⁻¹

private theorem correction_cocycle (b : Γ → A) (c : Γ × Γ → A)
    (hb : ∀ σ x, Commute (b σ) x)
    (hc : ∀ σ τ υ, c (σ, τ) * c (σ * τ, υ) = σ • c (τ, υ) * c (σ, τ * υ))
    (hδ : ∀ p x, Commute (defectCorrection b c p) x) (σ τ υ : Γ) :
    defectCorrection b c (σ * τ, υ) * defectCorrection b c (σ, τ) =
      σ • defectCorrection b c (τ, υ) * defectCorrection b c (σ, τ * υ) := by
  let d (s t : Γ) := b s * s • b t * (b (s * t))⁻¹
  have hd : d σ τ * d (σ * τ) υ = σ • d τ υ * d σ (τ * υ) := by
    unfold d
    rw [mul_assoc (b σ) (σ • b (τ * υ)), ← mul_assoc _ (b σ) _, (hb σ (σ • (b τ * τ • b υ * (b (τ * υ))⁻¹))).eq.symm]
    simp only [smul_mul', smul_inv', mul_smul, mul_assoc σ τ υ]
    group
  have he (s t : Γ) : defectCorrection b c (s, t) * d s t = c (s, t) := inv_mul_cancel_right _ _
  rw [(hδ (σ * τ, υ) _).eq]
  refine mul_right_cancel (show _ * (d σ τ * d (σ * τ) υ) = _ * (d σ τ * d (σ * τ) υ) from ?_)
  calc
    _ = c (σ, τ) * c (σ * τ, υ) := by
      rw [(hδ (σ * τ, υ) (d σ τ)).mul_mul_mul_comm, he, he]
    _ = _ := by
      rw [hc, hd, (hδ (σ, τ * υ) (σ • d τ υ)).mul_mul_mul_comm, ← smul_mul', he, he]

private theorem correct_cochain (b n : Γ → A) (c : Γ × Γ → A)
    (hb : ∀ σ x, Commute (b σ) x) (hδ : ∀ p x, Commute (defectCorrection b c p) x)
    (hc : ∀ p x, Commute (c p) x)
    (hn : ∀ σ τ, n σ * σ • n τ = defectCorrection b c (σ, τ) * n (σ * τ)) (σ τ : Γ) :
    n σ * b σ * σ • (n τ * b τ) * (n (σ * τ) * b (σ * τ))⁻¹ = c (σ, τ) := by
  rw [smul_mul', (hb σ (σ • n τ)).mul_mul_mul_comm, hn, (hδ _ _).eq]
  unfold defectCorrection
  dsimp only
  rw [(show n (σ * τ) * (c (σ, τ) * (b σ * σ • b τ * (b (σ * τ))⁻¹)⁻¹) *
    (b σ * σ • b τ) * (n (σ * τ) * b (σ * τ))⁻¹ = n (σ * τ) * c (σ, τ) * (n (σ * τ))⁻¹ by group)]
  rw [(hc _ _).symm.eq, mul_inv_cancel_right]

end Group

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  {G D S : GroupScheme (Spec (CommRingCat.of F))}

local notation "𝔸" => CommAlgCat.of F K
local notation "Γ" => K ≃ₐ[F] K

set_option maxHeartbeats 1400000 in
/-- A central lift of a cochain in the quotient by the simply connected
derived group can be modified to have any compatible central defect. -/
theorem exists_cochain_of_central_lift (hinv : IsLocalInvariant F K inv)
    (hG : IsConnectedReductive G) {d : D ⟶ G} (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    {f : G ⟶ S} (hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) f)
    (b : Γ → G.affinePoints 𝔸) (hb : IsLocallyConstant b) (hbz : ∀ σ, b σ ∈ (center G).carrier _)
    (c : Γ × Γ → G.affinePoints 𝔸) (hc : IsLocallyConstant c)
    (hcz : ∀ p, c p ∈ (center G).carrier _)
    (hcc : ∀ σ τ υ, c (σ, τ) * c (σ * τ, υ) = σ • c (τ, υ) * c (σ, τ * υ))
    (he : ∀ σ τ, G.affinePointsTarget f 𝔸 (b σ * σ • b τ * (b (σ * τ))⁻¹) =
      G.affinePointsTarget f 𝔸 (c (σ, τ))) :
    ∃ ζ : Γ → G.affinePoints 𝔸, IsLocallyConstant ζ ∧
      (∀ σ, G.affinePointsTarget f 𝔸 (ζ σ) = G.affinePointsTarget f 𝔸 (b σ)) ∧
      ∀ σ τ, ζ σ * σ • ζ τ * (ζ (σ * τ))⁻¹ = c (σ, τ) := by
  let j := D.affinePointsTarget d 𝔸
  have := hd.1.mono_overHom
  have hinj : Function.Injective j := fun _ _ h => (cancel_mono d.hom.hom).mp h
  let a := defectCorrection b c
  have ha (p) : a p ∈ (center G).carrier _ := by
    have hsm : p.1 • b p.2 ∈ (center G).carrier _ :=
      (center G).comp_mem (GaloisCocycle.arrow F K p.1) (hbz p.2)
    exact mul_mem (hcz p) (inv_mem (mul_mem (mul_mem (hbz p.1) hsm) (inv_mem (hbz _))))
  have hlc : IsLocallyConstant a := by
    have hsm := isLocallyConstant_smul_prod hb (AnisotropicTorusH2.isLocallyConstant_smul F K hG)
    exact hc.mul (((hb.comp_continuous continuous_fst).mul hsm).mul
      (hb.comp_continuous continuous_mul).inv).inv
  have hker (x : G.affinePoints 𝔸) : G.affinePointsTarget f 𝔸 x = 1 ↔ ∃ y, j y = x := by
    change x ≫ f.hom.hom = 1 ↔ ∃ y, y ≫ d.hom.hom = x
    rw [← mem_range_kernelι_iff, hf.2.2.2, SubgroupFunctor.mem_range]
  have hlift (p) : ∃ y, j y = a p := by
    apply (hker _).mp
    change G.affinePointsTarget f 𝔸 (c p * (b p.1 * p.1 • b p.2 * (b (p.1 * p.2))⁻¹)⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  choose α hα using hlift
  have hαloc : IsLocallyConstant α := by
    apply IsLocallyConstant.desc _ j _ hinj
    rwa [show j ∘ α = a from funext hα]
  have hαz (p) : α p ∈ (center D).carrier _ := by
    rw [hG.center_eq_comap_of_isDerivedSubgroup hd, SubgroupFunctor.mem_comap]
    change j (α p) ∈ (center G).carrier _
    rw [hα]
    exact ha p
  have hjs (σ : Γ) (x) : j (σ • x) = σ • j x := affinePointsTarget_smul d σ x
  have hb' := fun σ x => commute_of_mem_center (hbz σ) x
  have ha' := fun p x => commute_of_mem_center (ha p) x
  have hαc (σ τ υ) : α (σ * τ, υ) * α (σ, τ) = σ • α (τ, υ) * α (σ, τ * υ) := by
    apply hinj
    rw [map_mul, map_mul, hjs, hα, hα, hα, hα]
    exact correction_cocycle b c hb' hcc ha' σ τ υ
  obtain ⟨n, hn, hn'⟩ := exists_sc_defect hinv hG hd hD α hαloc hαz hαc
  refine ⟨fun σ => j (n σ) * b σ, (hn.comp j).mul hb, fun σ => ?_, ?_⟩
  · rw [map_mul, (hker _).mpr ⟨n σ, rfl⟩, one_mul]
  · refine correct_cochain b (fun σ => j (n σ)) c hb' ha'
      (fun p x => commute_of_mem_center (hcz p) x) ?_
    intro σ τ
    rw [← hjs, ← map_mul, hn', map_mul, hα]

end Langlands.Endoscopy.Rigid.Reductive
