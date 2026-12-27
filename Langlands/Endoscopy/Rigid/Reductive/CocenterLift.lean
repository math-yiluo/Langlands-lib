import Langlands.Endoscopy.Rigid.Reductive.CocenterCorrection
import Langlands.Endoscopy.Rigid.AnisotropicTorusRestrictionProof
import Langlands.Endoscopy.Rigid.QuotientMapSurjective
import Langlands.Endoscopy.Rigid.GerbeCocycles

/-! # Lifting rigid cocycles from the cocenter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Rigid.Reductive

open GroupScheme TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open AnisotropicTorusRestriction

universe u

set_option backward.isDefEq.respectTransparency false

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
  {G D Z : GroupScheme (Spec (CommRingCat.of F))} {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {z : Z ⟶ G} {f : G ⟶ S.toGrp} {W : UExtension F K}

local notation "𝔸" => CommAlgCat.of F K
local notation "Γ" => K ≃ₐ[F] K

private theorem lift_restriction [CharZero F] [Mono (z ≫ f).hom.hom]
    (c : RigidCocycle W (affinePoints S.toGrp 𝔸) (pointSubgroup K (z ≫ f))) :
    ∃ φ : U F K →* G.affinePoints 𝔸, IsAlgebraicHom φ ∧ (∀ x, φ x ∈ pointSubgroup K z) ∧
      (∀ (σ : Γ) x, φ (σ • x) = σ • φ x) ∧
      ∀ x, G.affinePointsTarget f 𝔸 (φ x) = c.val.val (W.incl x) := by
  obtain ⟨i, ψ, hψ⟩ := isAlgebraicHom_restrictCocycle W c
  have hm : ∀ y, ψ y ∈ pointSubgroup K (z ≫ f) := by
    intro y
    obtain ⟨x, rfl⟩ := levelProjSurjectiveViaSepClosed F K i y
    have h := restrictCocycle_mem W c x
    rw [hψ] at h
    exact h
  have hinj := QuotientMap.affinePointsTarget_injective (K := K) (z ≫ f)
  let l := (MonoidHom.ofInjective hinj).symm.toMonoidHom.comp (ψ.codRestrict _ hm)
  let t := l.comp (levelProj i)
  have ht (x) : Z.affinePointsTarget (z ≫ f) 𝔸 (t x) = restrictCocycle W c x := by
    rw [hψ]
    exact MonoidHom.apply_ofInjective_symm hinj (ψ.codRestrict _ hm (levelProj i x))
  have he (σ : Γ) (x) : t (σ • x) = σ • t x := by
    apply hinj
    rw [affinePointsTarget_smul, ht, ht, restrictCocycle_smul W
      (fun g _ => Subgroup.mem_center_iff.mpr fun h => mul_comm h g) (smul_mem_pointSubgroup _)]
  refine ⟨(Z.affinePointsTarget z 𝔸).comp t, ⟨i, (Z.affinePointsTarget z 𝔸).comp l, rfl⟩,
    fun x => ⟨t x, rfl⟩, fun σ x => ?_, fun x => ?_⟩
  · rw [MonoidHom.comp_apply, he, affinePointsTarget_smul]
    rfl
  · change (t x ≫ z.hom.hom) ≫ f.hom.hom = restrictCocycle W c x
    rw [Category.assoc, ← Grp.comp_hom_hom, ← ht]
    rfl

omit [IsSepClosure F K] in
private theorem central_lift [IsAlgClosed K] (hG : IsConnectedReductive G)
    {d : D ⟶ G} (hd : IsDerivedSubgroup d)
    (hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) f)
    (hfs : Function.Surjective (G.affinePointsTarget f 𝔸)) (s : affinePoints S.toGrp 𝔸) :
    ∃ g : G.affinePoints 𝔸, g ∈ (center G).carrier _ ∧ G.affinePointsTarget f 𝔸 g = s := by
  obtain ⟨x, rfl⟩ := hfs s
  obtain ⟨g, y, hg, hy⟩ := hG.exists_central_mul_derived hd K x
  have hk : G.affinePointsTarget f 𝔸 (D.affinePointsTarget d 𝔸 y) = 1 := by
    change (y ≫ d.hom.hom) ≫ f.hom.hom = 1
    rw [← mem_range_kernelι_iff, hf.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
  exact ⟨g, hg, by rw [hy, map_mul, hk, mul_one]⟩

set_option maxHeartbeats 1600000 in
/-- A rigid cocycle of the quotient by a simply connected derived subgroup
lifts when the original central subgroup embeds in the quotient. -/
theorem cocenter_surjective (hinv : IsLocalInvariant F K inv) (hW : W.IsCanonical inv)
    (hG : IsConnectedReductive G) {d : D ⟶ G} (hd : IsDerivedSubgroup d) (hD : IsSimplyConnected D)
    (hf : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) f)
    (hfs : Function.Surjective (G.affinePointsTarget f 𝔸))
    (hz : IsCentral z) [Mono (z ≫ f).hom.hom] :
    Function.Surjective (schemeMap W z (z ≫ f) f (𝟙 Z) (Category.id_comp _).symm) := by
  have := hinv.charZero_base
  have := hinv.charZero_sepClosure
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  intro x
  obtain ⟨c, rfl⟩ := Quotient.exists_rep x
  obtain ⟨s, ξ, hs, hproj, hξ, -⟩ := hW
  obtain ⟨φ, hφa, hφZ, hφσ, hφ⟩ := lift_restriction (z := z) (f := f) c
  have hφc : ∀ x, φ x ∈ Subgroup.center (G.affinePoints 𝔸) :=
    fun x => pointSubgroup_le_center hz (hφZ x)
  let a (p : Γ × Γ) := φ (ξ p.1 p.2)
  have hac : IsLocallyConstant a :=
    (Transgression.IsAlgebraicHom.isLocallyConstant hφa).comp_continuous (continuous_xi W hs hξ)
  have haz (p) : a p ∈ (center G).carrier _ := by
    obtain ⟨u, hu⟩ := hφZ (ξ p.1 p.2)
    dsimp only [a]
    rw [← hu]
    exact hz _ u
  have ha (σ τ υ : Γ) : a (σ, τ) * a (σ * τ, υ) = σ • a (τ, υ) * a (σ, τ * υ) := by
    dsimp only [a]
    rw [← hφσ, ← map_mul, ← map_mul, smul_xi_mul W hproj hξ]
  choose l hlz hl using central_lift hG hd hf hfs
  let b (σ : Γ) := l (c.val.val (s σ))
  have hb : IsLocallyConstant b := (c.property.1.comp_continuous hs).comp l
  have hbf (σ) : G.affinePointsTarget f 𝔸 (b σ) = c.val.val (s σ) := hl _
  have he (σ τ : Γ) : G.affinePointsTarget f 𝔸 (b σ * σ • b τ * (b (σ * τ))⁻¹) =
      G.affinePointsTarget f 𝔸 (a (σ, τ)) := by
    dsimp only [a]
    rw [map_mul, map_mul, map_inv, affinePointsTarget_smul, hbf, hbf, hbf, hφ]
    have h : W.incl (ξ σ τ) * s (σ * τ) = s σ * s τ := by rw [hξ, inv_mul_cancel_right]
    have H := congrArg c.val.val h
    rw [c.val.property, W.smul_def, W.proj_incl, one_smul, c.val.property, W.smul_def, hproj] at H
    rw [← H, mul_inv_cancel_right]
  obtain ⟨ζ, hζ, hζf, hζd⟩ := exists_cochain_of_central_lift hinv hG hd hD hf b hb
    (fun _ => hlz _) a hac haz ha he
  obtain ⟨e, hec, hed⟩ := W.exists_decomposition s hs hproj
  let y : Cocycle W.carrier (G.affinePoints 𝔸) := ⟨fun w => φ (e w) * ζ (W.proj w),
    W.cocycle_of_decomposition hproj hξ hed φ hφc hφσ ζ hζd⟩
  have hy : IsRigidCocycle W _ (pointSubgroup K z) y := by
    refine ⟨?_, φ, hφa, hφZ, W.cocycle_of_decomposition_incl hξ hed φ ζ hζd⟩
    exact ((Transgression.IsAlgebraicHom.isLocallyConstant hφa).comp_continuous hec).mul
      (hζ.comp_continuous W.continuous_proj)
  refine ⟨Quotient.mk _ ⟨y, hy⟩, ?_⟩
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply Subtype.ext
  funext w
  change G.affinePointsTarget f 𝔸 (φ (e w) * ζ (W.proj w)) = c.val.val w
  rw [map_mul, hζf, hbf, hφ]
  have H := congrArg c.val.val (hed w)
  rwa [c.val.property, W.smul_def, W.proj_incl, one_smul] at H

end Langlands.Endoscopy.Rigid.Reductive
