import Langlands.Stabilization.Geometric.RelativeHeightSurjectivity
import Langlands.GroupScheme.Rational.MaximalSplitTorusExtension
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.RelativeRankReduction
import Langlands.GroupScheme.Derived.MaximalSplitTorusProof
import Langlands.GroupScheme.Derived.CentralSplitTorusProductProof
import Langlands.GroupScheme.Derived.SemisimpleProof
import Langlands.GroupScheme.Derived.RepresentabilityProof
import Langlands.GroupScheme.SimplyConnected.SemisimpleFieldExtensionProof
import Langlands.GroupScheme.Reductive.TitsIndexSplitRankProof
import Langlands.GroupScheme.SimplyConnected.CoverPreimageCharacterExtension
import Langlands.GroupScheme.Torus.MultiplicativeTypeSplitCriterion
import Mathlib.Algebra.Category.Grp.Injective

/-! # Surjectivity of relative height projections -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

private theorem character_ext_isogeny {B : Scheme.{u}}
    {D A : GroupScheme B} {T : CommGroupScheme B}
    (e : D ⟶ T.toGrp) (c : A ⟶ T.toGrp)
    (hp : IsCentralIsogeny (prodHom e c (fun _ _ _ => Commute.all _ _)))
    {χ ψ : rationalCharacters T.toGrp}
    (he : characterRestrict e χ = characterRestrict e ψ)
    (hc : characterRestrict c χ = characterRestrict c ψ) : χ = ψ := by
  let p := prodHom e c (fun _ _ _ => Commute.all _ _)
  have : IsFinite p.hom.hom.left := hp.isFinite
  have : Flat p.hom.hom.left := hp.flat
  have : Surjective p.hom.hom.left := hp.surjective
  have : Epi p.hom.hom := Over.epi_of_epi_left _
  apply CoverPreimage.characterRestrict_injective_of_epi p
  change Additive.ofMul (p ≫ χ.toMul) = Additive.ofMul (p ≫ ψ.toMul)
  apply congrArg Additive.ofMul
  dsimp only [p]
  rw [prodHom_comp _ _ χ.toMul _ (fun _ _ _ => Commute.all _ _),
    prodHom_comp _ _ ψ.toMul _ (fun _ _ _ => Commute.all _ _)]
  exact prodHom_congr (congrArg Additive.toMul he) (congrArg Additive.toMul hc) _ _

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {M G : GroupScheme (Spec (CommRingCat.of F))}
  {S : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "b" => algebraBaseMap F K
local notation "L" => GroupScheme.baseChange b

private theorem split_characters (hs : IsSplitTorus S.toGrp) :
    Function.Bijective (rationalCharacters.baseChange (G := S.toGrp) b) :=
  IsSplitTorus.characterLattice_baseChange_bijective b S hs

private theorem exists_multiple_on_maximal (hG : IsConnectedReductive G)
    (s : S.toGrp ⟶ G) (hs : IsMaximalSplitTorus s)
    (χ : rationalCharacters ((L).obj G)) :
    ∃ (n : ℕ) (_ : n ≠ 0) (ψ : rationalCharacters G),
      rationalCharacters.baseChange b (characterRestrict s ψ) =
        n • characterRestrict ((L).map s) χ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨D, d, _, _, hd⟩ := derivedSubgroupRepresentability F G
  obtain ⟨SD, j, e, hj, he, hje⟩ := derivedMaximalSplitTorus F G D d hG hd S s hs
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G hG).1
  let c : A ⟶ S := Additive.ofMul (hs.centralSplitTorusLift ha.1)
  have hc : CommGroupScheme.groupHom c ≫ s = a := hs.centralSplitTorusLift_comp ha.1
  have hp := derivedCentralSplitTorusProduct F G D d hG hd S SD A s j e a c hs hj he hje ha hc
  obtain ⟨ξ, hξ⟩ := (split_characters (K := K) hs.isSplitSubtorus.1).2
    (characterRestrict ((L).map s) χ)
  let R := (characterRestrict a).range
  have hR : R.FiniteIndex := (characterRestriction F G hG A a ha).2
  obtain ⟨ψ, hψ⟩ := R.nsmul_index_mem (characterRestrict (CommGroupScheme.groupHom c) ξ)
  refine ⟨R.index, hR.index_ne_zero, ψ, ?_⟩
  rw [← hξ, ← map_nsmul]
  apply congrArg (rationalCharacters.baseChange b)
  apply character_ext_isogeny _ _ hp
  · have hD := derivedSubgroupSemisimple F G D d hG hd
    have hDK := (isSemisimpleFieldExtension F K D hD).subsingleton_rationalCharacters
    have hz (ρ : rationalCharacters ((L).obj G)) :
        characterRestrict ((L).map (CommGroupScheme.groupHom e))
          (characterRestrict ((L).map s) ρ) = 0 := by
      rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, ← Functor.map_comp,
        ← hje, Functor.map_comp, characterRestrict_comp, AddMonoidHom.comp_apply,
        hDK.elim (characterRestrict ((L).map d) ρ) 0, map_zero]
    apply (split_characters (K := K) hj.isSplitSubtorus.1).1
    simp only [map_nsmul, rationalCharacters.baseChange_characterRestrict, hξ, hz, smul_zero]
  · rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, hc, map_nsmul]
    exact hψ

/-- A local ambient character on any global split torus agrees up to
a positive multiple with the restriction of a global ambient character. -/
theorem exists_multiple_on_split_torus (hG : IsConnectedReductive G)
    (s : S.toGrp ⟶ G) (hs : IsSplitTorus S.toGrp)
    (χ : rationalCharacters ((L).obj G)) :
    ∃ (n : ℕ) (_ : n ≠ 0) (ψ : rationalCharacters G),
      rationalCharacters.baseChange b (characterRestrict s ψ) =
        n • characterRestrict ((L).map s) χ := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨S', π, j, hj, hπ, _⟩ := hs.exists_factor_isSplitSubtorus' s
  obtain ⟨T, i, hi, f, hf⟩ := exists_maximalSplitTorus_extension G j hj
  obtain ⟨n, hn, ψ, hψ⟩ := exists_multiple_on_maximal (K := K) hG i hi χ
  refine ⟨n, hn, ψ, ?_⟩
  rw [← hπ, ← hf, ← Category.assoc, characterRestrict_comp, AddMonoidHom.comp_apply,
    rationalCharacters.baseChange_characterRestrict, hψ, map_nsmul]
  simp only [Functor.map_comp, characterRestrict_comp, AddMonoidHom.comp_apply]

theorem projectRelative_surjective (i : M ⟶ G)
    (hM : IsConnectedReductive M) (hG : IsConnectedReductive G) :
    Function.Surjective (projectRelative b i) := by
  intro x
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F M hM).1
  have hinj := (characterRestriction F M hM A a ha).1
  obtain ⟨y, hy⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    (characterRestrict a) hinj x.val
  let e := AddEquiv.ofBijective (rationalCharacters.baseChange (G := A.toGrp) b)
    (split_characters (K := K) ha.1.1.1)
  let z := y.comp e.symm.toAddMonoidHom
  have hz (ψ : rationalCharacters A.toGrp) :
      z (rationalCharacters.baseChange b ψ) = y ψ := by
    change y (e.symm (e ψ)) = _
    rw [e.symm_apply_apply]
  refine ⟨⟨z.comp (characterRestrict ((L).map a)), ?_⟩, ?_⟩
  · rw [relativeHeight, LinearMap.mem_ker]
    apply AddMonoidHom.ext
    intro χ
    change z (characterRestrict ((L).map a) (characterRestrict ((L).map i) χ)) = 0
    rw [← AddMonoidHom.comp_apply (characterRestrict ((L).map a)),
      ← characterRestrict_comp, ← Functor.map_comp]
    obtain ⟨n, hn, ψ, hψ⟩ := exists_multiple_on_split_torus (K := K) hG (a ≫ i) ha.1.1.1 χ
    have hx : ambientHeight i x.val = 0 := LinearMap.mem_ker.mp x.property
    have heq := congrArg z hψ
    rw [hz, characterRestrict_comp, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply y, hy, map_nsmul] at heq
    have hzero : x.val (characterRestrict i ψ) = 0 :=
      congrArg (fun w : HeightSpace G => w ψ) hx
    rw [hzero, nsmul_eq_mul] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left (Nat.cast_ne_zero.mpr hn)
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro χ
    change z (characterRestrict ((L).map a) (rationalCharacters.baseChange b χ)) = x.val χ
    rw [← rationalCharacters.baseChange_characterRestrict, hz, ← AddMonoidHom.comp_apply, hy]

theorem relativeHeightSurjectivity : RelativeHeightSurjectivity.{u} := by
  constructor
  · intro F K _ _ _ M G i hM hG
    exact projectRelative_surjective (K := K) i hM hG
  · intro F _ _ M G i hM hG V v hv hf hn
    exact exists_ne_zero_of_notMem_geometricPlaces i hv hf
      (projectRelative_surjective (K := AtPlace F v) i hM hG) hn

end Langlands.Stabilization.Geometric
