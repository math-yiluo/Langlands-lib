import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.GroupScheme.Dynamic.UnipotentCocharacterConjugacy
import Langlands.GroupScheme.Lie.SmoothFibreRanks
import Langlands.GroupScheme.Rational.AnisotropicGaloisParabolicIntersectionLevi
import Langlands.GroupScheme.Rational.DynamicLeviConjugacyReduction
import Langlands.GroupScheme.Rational.TypeE6MarkedParabolicDimensions

/-! # Levi descent from a quadratic parabolic orbit -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

section Limit

variable {K : Type u} [Field K] {J G P M : GroupScheme (Spec (CommRingCat.of K))}

private theorem exists_conjugateCentralizer_of_limitIso [IsAffineHom G.X.hom] [IsSeparated G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    {j : P ⟶ G} (hP : (Dynamic.parabolic χ).IsRepresentedBy j)
    (f : J ⟶ P) (q : P ⟶ M) [IsIso (f ≫ q)]
    (hU : SubgroupFunctor.range (kernelι q ≫ j) = Dynamic.unipotent χ) :
    ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X,
      SubgroupFunctor.range (f ≫ j ≫ (G.innerIso g).inv) = Dynamic.centralizer χ := by
  let a := asIso (f ≫ q)
  let r : P ⟶ J := q ≫ a.inv
  have hfr : f ≫ r = 𝟙 J := (Category.assoc f q a.inv).symm.trans a.hom_inv_id
  let : Mono j.hom.hom := hP.1
  have hker (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ P.X) :
      x ≫ r.hom.hom = 1 ↔ x ≫ j.hom.hom ∈ (Dynamic.unipotent χ).carrier T := by
    have hx : x ≫ r.hom.hom = 1 ↔ x ≫ q.hom.hom = 1 := by
      change (x ≫ q.hom.hom) ≫ a.inv.hom.hom = 1 ↔ x ≫ q.hom.hom = 1
      rw [← MonObj.one_comp a.inv.hom.hom]
      exact (cancel_mono a.inv.hom.hom)
    rw [hx, ← mem_range_kernelι_iff, ← hU]
    rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y, by rw [Grp.comp_hom_hom, Category.assoc]⟩
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      apply (cancel_mono j.hom.hom).mp
      rwa [Category.assoc, ← Grp.comp_hom_hom]
  let ψ := (DynamicLeviConjugacy.parabolicCocharacter χ hP ≫ r) ≫ f ≫ j
  obtain ⟨g, hg, hψ⟩ := Dynamic.exists_unipotent_conj_of_mul_inv_mem χ ψ
    (DynamicLeviConjugacy.leviCocharacter_mul_inv_mem (hj := hP) f r hfr hker)
  exact ⟨g, DynamicLeviConjugacy.range_comp_innerIso_inv_eq_centralizer
    (hj := hP) f r hfr hker hg hψ⟩

private theorem range_kernel_affine_limit [IsAffine G.X.left]
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) :
    SubgroupFunctor.range (kernelι (Corepresented.limitGroupHom (Dynamic.Affine.cocharacter χ)) ≫
      Dynamic.Affine.parabolicHom χ) = Dynamic.unipotent χ := by
  let χ₀ := Dynamic.Affine.cocharacter χ
  let q := Corepresented.limitGroupHom χ₀
  let j := Dynamic.Affine.parabolicHom χ
  let e := Corepresented.unipotentIsoKernel χ₀
  have he : e.hom ≫ kernelι q ≫ j = Dynamic.Affine.unipotentHom χ := by
    have h := Corepresented.unipotentIsoKernel_hom_comp χ₀
    dsimp only [j, Dynamic.Affine.parabolicHom, Dynamic.Affine.unipotentHom]
    simpa only [Category.assoc] using congrArg (· ≫ (AffineCoordinates.groupSchemeIso G).hom) h
  rw [← SubgroupFunctor.range_iso_comp e (kernelι q ≫ j), he]
  exact (Dynamic.Affine.isRepresentedBy_unipotentHom χ).2

end Limit

section Levi

variable (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
  [FiniteDimensional F K] [IsGalois F K]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "BG" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "GK" => Functor.obj BG G

private local instance affineUpper : IsAffine (GK).X.left := isAffine_of_isAffineHom (GK).X.hom

/-- When the Levi dimension fills the lower bound for the quadratic orbit
intersection, the resulting rational subgroup is a conjugate of that Levi
after the quadratic extension. -/
theorem IsAnisotropic.exists_conjugateDynamicLevi_over_quadratic
    (hAni : IsAnisotropic G) (hG : IsSemisimple G) (hK : Module.finrank F K = 2)
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ GK)
    (hP : IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ)) (c : ℕ)
    (hPdim : haveI := hP.isClosedSubgroup.isAffineHom
      Lie.dimension GK ≤ Lie.dimension (Dynamic.Affine.parabolicScheme χ) + c)
    (hMdim : haveI := (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
      Lie.dimension (Dynamic.Affine.centralizerScheme χ) + 2 * c ≤ Lie.dimension GK) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (i : H ⟶ G),
      IsClosedSubgroup i ∧ IsConnectedReductive H ∧
      ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ (GK).X,
        (Dynamic.centralizer χ).IsRepresentedBy ((BG).map i ≫ ((GK).innerIso g).inv) := by
  obtain ⟨H, i, hi, hH, hbound, f, hf, hfclosed⟩ :=
    hAni.exists_reductive_subgroup_of_parabolic_orbit F K G hG χ hP c hPdim
  let M := Dynamic.Affine.centralizerScheme χ
  let z := Dynamic.Affine.centralizerHom χ
  let q := Corepresented.limitGroupHom (Dynamic.Affine.cocharacter χ)
  let : IsAffineHom H.X.hom := hi.isAffineHom
  let : LocallyOfFiniteType H.X.hom := hi.locallyOfFiniteType
  let : IsAffineHom M.X.hom := (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
  let H_K := (BG).obj H
  let hHK := connectedReductiveFieldExtensionStatement F K H hH
  let hGK := connectedReductiveFieldExtensionStatement F K G hG.isConnectedReductive
  let hM := dynamicCentralizerReductive K GK hGK χ M z
    (Dynamic.Affine.isClosedSubgroup_centralizerHom χ) (Dynamic.Affine.isRepresentedBy_centralizerHom χ)
  let : IsAffineHom H_K.X.hom := hHK.isAffineHom
  let : Smooth H_K.X.hom := hHK.smooth
  let : ConnectedSpace H_K.X.left := hHK.connectedSpace
  let : Smooth M.X.hom := hM.smooth
  let : ConnectedSpace M.X.left := hM.connectedSpace
  let : IsAffineHom (GK).X.hom := hGK.isAffineHom
  let : IsSeparated (GK).X.hom := hGK.isSeparated
  let l : H_K ⟶ M := f ≫ q
  let : Mono l.hom.hom := hfclosed.mono_overHom
  have hl_le : Lie.dimension H_K ≤ Lie.dimension M :=
    LinearMap.finrank_le_finrank_of_injective (R := K) (Lie.targetMapLinear_injective l K)
  have hl_ge : Lie.dimension M ≤ Lie.dimension H_K := by
    have hd := Lie.dimension_fieldExtension (L := K) H
    change Lie.dimension H_K = Lie.dimension H at hd
    rw [hd]
    change Lie.dimension M + 2 * c ≤ Lie.dimension GK at hMdim
    rw [hK] at hbound
    omega
  let : IsIso (f ≫ Corepresented.limitGroupHom (Dynamic.Affine.cocharacter χ)) :=
    Lie.isIso_of_mono_of_dimension_eq l (le_antisymm hl_le hl_ge)
  obtain ⟨g, hg⟩ := exists_conjugateCentralizer_of_limitIso χ
    (Dynamic.Affine.isRepresentedBy_parabolicHom χ) f q (range_kernel_affine_limit χ)
  let v := (BG).map i ≫ ((GK).innerIso g).inv
  have hv : SubgroupFunctor.range v = Dynamic.centralizer χ := by
    change SubgroupFunctor.range ((BG).map i ≫ ((GK).innerIso g).inv) = _
    rw [← hf, Category.assoc]
    exact hg
  have hcl : IsClosedSubgroup v :=
    (hi.baseChange (algebraBaseMap F K)).comp_iso ((GK).innerIso g).symm
  exact ⟨H, i, hi, hH, g, hcl.mono_overHom, hv⟩

end Levi

/-- The quadratic parabolic orbit in an anisotropic semisimple group has a
ground-field reductive subgroup whose quadratic extension is conjugate to
the dynamic Levi when the Levi dimension meets the orbit bound. -/
def AnisotropicQuadraticLeviDescentStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K], Module.finrank F K = 2 →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom], IsAnisotropic G → IsSemisimple G →
      let B := GroupScheme.baseChange (algebraBaseMap F K)
      let G_K := B.obj G
      haveI : IsAffine G_K.X.left := isAffine_of_isAffineHom G_K.X.hom
      ∀ (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G_K)
        (hP : IsParabolicSubgroup (Dynamic.Affine.parabolicHom χ)) (c : ℕ),
        haveI := hP.isClosedSubgroup.isAffineHom
        haveI := (Dynamic.Affine.isClosedSubgroup_centralizerHom χ).isAffineHom
        Lie.dimension G_K ≤ Lie.dimension (Dynamic.Affine.parabolicScheme χ) + c →
        Lie.dimension (Dynamic.Affine.centralizerScheme χ) + 2 * c ≤ Lie.dimension G_K →
        ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (i : H ⟶ G),
          IsClosedSubgroup i ∧ IsConnectedReductive H ∧
          ∃ g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G_K.X,
            (Dynamic.centralizer χ).IsRepresentedBy (B.map i ≫ (G_K.innerIso g).inv)

theorem anisotropicQuadraticLeviDescent : AnisotropicQuadraticLeviDescentStatement.{u} := by
  intro F K _ _ _ _ _ _ hK G _ _ hAni hG
  dsimp only
  exact hAni.exists_conjugateDynamicLevi_over_quadratic F K G hG hK

end Langlands.GroupScheme
