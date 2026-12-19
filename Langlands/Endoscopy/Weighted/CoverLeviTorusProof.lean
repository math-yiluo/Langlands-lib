import Langlands.Endoscopy.Weighted.CoverLeviTorusCentral
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Torus.Multiplication

/-!
# The torus of `R_sc` in `L_sc` and its map to `A_R`: proof
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.CoverPreimage GroupScheme.RealTorusSpace
open Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C}
  {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)}
  {Q : Finset E} {FLv : FaceLevi Rr V Q}

namespace CoverLevi

/-- The preimage `L_sc` of the Levi subgroup `L_Q` in the simply connected cover is the
centralizer of a cocharacter of the cover. -/
theorem exists_cocharacter_torusCentralizer_levi (CL : CoverLevi FLv) :
    ∃ Ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ CL.cover,
      (torusCentralizer Ψ).IsRepresentedBy CL.incl := by
  have hG : IsConnectedReductive P.D := CL.isCover.isConnectedReductive
  have : IsAffineHom P.D.X.hom := hG.isAffineHom
  have : Smooth P.D.X.hom := hG.smooth
  have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := CL.mono_d
  obtain ⟨Z, iZ, hic, hm⟩ := CL.exists_centralFppfCover
  let χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ P.D :=
    CommGroupScheme.groupHom (FLv.ν ≫ V.f) ≫ i₀
  obtain ⟨Ψ, hΨ⟩ := exists_cover_cocharacter CL.d CL.π hπ hic hm χ
  have hT : IsTorus (Gm (Spec (CommRingCat.of F))).toGrp := isSplitTorus_gm.isTorus
  refine ⟨Ψ, ?_⟩
  have h1 : torusCentralizer Ψ =
      (SubgroupFunctor.range FLv.incl).comap (CL.π ≫ CL.d) := by
    rw [← hπ.torusCentralizer_comap hT Ψ,
      ← torusCentralizer_comp_comap_of_mono (Ψ ≫ CL.π) CL.d,
      ← SubgroupFunctor.comap_comp, Category.assoc, hΨ,
      torusCentralizer_gm_eq_dynamicCentralizer, FLv.represents.2]
  rw [h1]
  exact CL.preimage

/-- `L_sc` is connected reductive. -/
theorem isConnectedReductive_levi (CL : CoverLevi FLv) : IsConnectedReductive CL.levi := by
  obtain ⟨Ψ, hΨ⟩ := CL.exists_cocharacter_torusCentralizer_levi
  have hC : IsConnectedReductive CL.cover :=
    CL.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom CL.cover.X.hom := hC.isAffineHom
  have : IsAffine CL.cover.X.left := isAffine_of_isAffineHom CL.cover.X.hom
  have hΨd : (Dynamic.centralizer Ψ).IsRepresentedBy CL.incl := by
    rwa [← torusCentralizer_gm_eq_dynamicCentralizer]
  have hcl : IsClosedSubgroup CL.incl :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer Ψ hΨd
  exact dynamicCentralizerReductive F CL.cover hC Ψ CL.levi _ hcl hΨd

/-- The Levi subgroup `R` of `D` is connected reductive. -/
theorem isConnectedReductive_R (CL : CoverLevi FLv) : IsConnectedReductive L.R := by
  have hG : IsConnectedReductive P.D := CL.isCover.isConnectedReductive
  have : IsAffineHom P.D.X.hom := hG.isAffineHom
  have : IsAffine P.D.X.left := isAffine_of_isAffineHom P.D.X.hom
  have hχ : (Dynamic.centralizer (CommGroupScheme.groupHom
      (centralizingCocharacter V.split (CommGroupScheme.groupHom V.f ≫ i₀)) ≫
        CommGroupScheme.groupHom V.f ≫ i₀)).IsRepresentedBy (L.l ≫ L.p) := by
    rw [centralizingCocharacter_spec V.split]
    exact V.centralizer
  have hcl : IsClosedSubgroup (L.l ≫ L.p) :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ hχ
  exact dynamicCentralizerReductive F P.D hG _ L.R _ hcl hχ

end CoverLevi

/-- The map `V.fM : A_R → R` is central. -/
theorem LeviTorus.isCentral_fM
    (V : LeviTorus Rr (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _)) : IsCentral V.fM :=
  isCentral_of_range_le_torusCentralizer V.centralizer.1
    (by rw [V.inLevi]; exact V.centralizer.2.le)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Restriction of characters along a composite whose first factor comes from a homomorphism of
commutative group schemes. -/
theorem restrictCharacter_groupHom_comp {A B : CommGroupScheme (Spec (CommRingCat.of F))}
    {N : GroupScheme (Spec (CommRingCat.of F))} (g : A ⟶ B) (f : B.toGrp ⟶ N)
    (χ : rationalCharacters N) :
    restrictCharacter (CommGroupScheme.groupHom g ≫ f) χ = g ≫ restrictCharacter f χ :=
  congrArg Additive.ofMul (Category.assoc _ _ _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem groupHom_comp {A B D : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ B) (g : B ⟶ D) :
    CommGroupScheme.groupHom (f ≫ g) =
      CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom g :=
  rfl

/-- **The torus `A_{R_sc}` of `R_sc` in `L_sc`** (Waldspurger 2009, §4.4): a power of the split
component of `R_sc`, with its map to the torus of `R`. -/
theorem coverLeviTorus : CoverLeviTorusStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P C L E _ _ _ A₀ i₀ R Rr V Q FLv CL
  obtain ⟨hRsc, -, A, k, hk, hcent⟩ := CL.exists_splitComponent_torusCentralizer
  have hR : IsConnectedReductive L.R := CL.isConnectedReductive_R
  obtain ⟨⟨AR, kR, hkR⟩, -⟩ := splitComponentStatement F L.R hR
  have hA : IsSplitTorus A.toGrp := hk.1.1.1
  have hAR : IsSplitTorus AR.toGrp := hkR.1.1.1
  obtain ⟨g₁, hg₁⟩ := hkR.exists_factor V.split V.isCentral_fM
  obtain ⟨g₂, hg₂⟩ := hkR.exists_factor hA (CL.isCentral_comp_πR k hk.1.2)
  let G₁ : V.torus ⟶ AR := Additive.ofMul g₁
  let G₂ : A ⟶ AR := Additive.ofMul g₂
  have hG₁ : CommGroupScheme.groupHom G₁ ≫ kR = V.fM := hg₁
  have hG₂ : CommGroupScheme.groupHom G₂ ≫ kR = k ≫ CL.πR := hg₂
  -- restriction of characters along `A_R → A_{R}` (through `R`) is injective
  have hinj0 : ∀ δ : characterLattice AR, G₁ ≫ δ = 0 → δ = 0 := by
    intro δ hδ
    have := hkR.finiteIndex_range_characterRestrict hR
    obtain ⟨n, hn, c, hc⟩ := exists_nsmul_mem_of_finiteIndex (characterRestrict kR).range δ
    have hres : restrictCharacter V.fM c = 0 := by
      rw [← hG₁, restrictCharacter_groupHom_comp]
      change G₁ ≫ characterRestrict kR c = 0
      rw [hc, Preadditive.comp_nsmul, hδ, smul_zero]
    have h0 : restrictCharacter V.fM (0 : rationalCharacters L.R) = 0 :=
      congrArg Additive.ofMul (MonObj.comp_one _)
    have hc0 : c = 0 := congrArg Subtype.val
      (V.injective ⟨c, fun _ => rfl⟩ ⟨0, fun _ => rfl⟩ (by rw [hres, h0]))
    rw [hc0, map_zero] at hc
    exact hAR.eq_zero_of_nsmul_eq_zero hn hc.symm
  have hinj : ∀ δ δ' : characterLattice AR, G₁ ≫ δ = G₁ ≫ δ' → δ = δ' := by
    intro δ δ' h
    exact sub_eq_zero.1 (hinj0 _ (by rw [Preadditive.comp_sub, h, sub_self]))
  have hfin : ∀ ψ : characterLattice V.torus, ∃ n : ℕ, 0 < n ∧
      ∃ χ : characterLattice AR, G₁ ≫ χ = n • ψ := by
    intro ψ
    obtain ⟨n, hn, χ, hχ⟩ := V.finiteIndex ψ
    refine ⟨n, hn, restrictCharacter kR χ.val, ?_⟩
    rw [← restrictCharacter_groupHom_comp, hG₁, hχ]
  obtain ⟨e, g', he, hg'⟩ :=
    IsSplitTorus.exists_comp_eq_nsmul_of_characters V.split hAR G₁ hinj hfin
  let τ : A ⟶ V.torus := G₂ ≫ g'
  let fM : A.toGrp ⟶ CL.small := CommGroupScheme.groupHom (e • 𝟙 A) ≫ k
  have hτ' : (e • 𝟙 A) ≫ G₂ = τ ≫ G₁ := by
    change _ = (G₂ ≫ g') ≫ G₁
    rw [Category.assoc, hg', Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp,
      Category.comp_id]
  have hres : ∀ χ : rationalCharacters CL.small,
      restrictCharacter fM χ = e • restrictCharacter k χ := by
    intro χ
    rw [restrictCharacter_groupHom_comp, Preadditive.nsmul_comp, Category.id_comp]
  have h6 : fM ≫ CL.πR = CommGroupScheme.groupHom τ ≫ V.fM := by
    change (CommGroupScheme.groupHom (e • 𝟙 A) ≫ k) ≫ CL.πR = _
    rw [Category.assoc, ← hG₂, ← hG₁, ← Category.assoc, ← Category.assoc, ← groupHom_comp,
      ← groupHom_comp, hτ']
  have hAt : IsTorus A.toGrp := hA.isTorus
  have : IsAffine A.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus A.toGrp hAt
  refine ⟨A, fM, τ, hA, ?_, ?_, ?_, ?_, h6, ?_⟩
  · -- finitely many relative roots
    have : Smooth CL.levi.X.hom := CL.isConnectedReductive_levi.smooth
    exact hA.finite_relativeRoots _
  · -- the centralizer of the torus in `L_sc` is `R_sc`
    have hmul : CommGroupScheme.groupHom (e • 𝟙 A) = multiplication A.toGrp (e : ℤ) := by
      rw [multiplication, zpow_natCast]
      rfl
    have hfs := hAt.flat_and_surjective_multiplication (n := (e : ℤ)) (by exact_mod_cast he.ne')
    have := hfs.1
    have := hfs.2
    have : QuasiCompact (multiplication A.toGrp (e : ℤ)).hom.hom.left := inferInstance
    change (torusCentralizer ((CommGroupScheme.groupHom (e • 𝟙 A) ≫ k) ≫ CL.rIncl)).IsRepresentedBy
      CL.rIncl
    rw [Category.assoc, hmul, torusCentralizer_comp_of_fpqc]
    exact hcent
  · -- restriction of characters is injective
    have hinjk := characterRestrict_injective_of_centralSplitTorusCharacter
      centralSplitTorusCharacter hRsc hk
    intro χ χ' h
    rw [hres, hres] at h
    have h' : restrictCharacter k χ.val = restrictCharacter k χ'.val :=
      sub_eq_zero.1 (hA.eq_zero_of_nsmul_eq_zero he (by rw [smul_sub, h, sub_self]))
    exact Subtype.ext (hinjk h')
  · -- every character has a positive multiple restricted from `R_sc`
    intro ψ
    have := hk.finiteIndex_range_characterRestrict hRsc
    obtain ⟨n, hn, χ, hχ⟩ := exists_nsmul_mem_of_finiteIndex (characterRestrict k).range ψ
    refine ⟨n * e, Nat.mul_pos hn he, ⟨χ, fun _ => rfl⟩, ?_⟩
    rw [hres]
    change e • characterRestrict k χ = _
    rw [hχ, smul_smul, mul_comm]
  · -- `τ` is injective on real cocharacters
    have hπ := CL.isCover.isSimplyConnectedCover.isCentralIsogeny
    have := CL.mono_d
    obtain ⟨N, hNpos, hN⟩ := (isCentralFppfCover_of_isCentralIsogeny hπ).exponent
    have : IsClosedImmersion k.hom.hom.left := hk.1.1.2
    have : Mono k.hom.hom := Over.mono_of_mono_left _
    have : Mono (CL.rIncl ≫ CL.incl).hom.hom := CL.preimageR.1
    have hz : Mono (k ≫ CL.rIncl ≫ CL.incl).hom.hom := by
      rw [Grp.comp_hom_hom]
      infer_instance
    have hinjτ : Function.Injective (cocharacterMapInt τ) := by
      rw [injective_iff_map_eq_zero]
      intro ν hν
      change ν ≫ τ = 0 at hν
      let y := CommGroupScheme.groupHom (e • ν) ≫ k ≫ CL.rIncl ≫ CL.incl
      have hy : y ≫ CL.π ≫ CL.d =
          CommGroupScheme.groupHom (0 : Gm (Spec (CommRingCat.of F)) ⟶ V.torus) ≫
            V.fM ≫ L.l ≫ L.p := by
        have h1 : CommGroupScheme.groupHom (e • ν) =
            CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom (e • 𝟙 A) := by
          rw [← groupHom_comp, Preadditive.comp_nsmul, Category.comp_id]
        have h0 : CommGroupScheme.groupHom (0 : Gm (Spec (CommRingCat.of F)) ⟶ V.torus) =
            CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom τ := by
          rw [← groupHom_comp, hν]
        have h6' : CommGroupScheme.groupHom (e • 𝟙 A) ≫ k ≫ CL.πR =
            CommGroupScheme.groupHom τ ≫ V.fM := by
          rw [← h6, Category.assoc]
        simp only [y, Category.assoc]
        rw [CL.comp_eq, h1, h0, Category.assoc, ← Category.assoc k, ← Category.assoc
          (CommGroupScheme.groupHom (e • 𝟙 A)), h6', Category.assoc, Category.assoc]
      have hy1 : y.hom.hom ≫ CL.π.hom.hom = 1 := by
        apply (cancel_mono CL.d.hom.hom).1
        rw [MonObj.one_comp, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hy,
          Grp.comp_hom_hom]
        exact MonObj.one_comp _
      have hyN := hN _ y.hom.hom hy1
      have hpow : y.hom.hom ^ N =
          (CommGroupScheme.groupHom (N • e • ν)).hom.hom ≫ (k ≫ CL.rIncl ≫ CL.incl).hom.hom := by
        change ((CommGroupScheme.groupHom (e • ν)) ≫ (k ≫ CL.rIncl ≫ CL.incl)).hom.hom ^ N = _
        rw [Grp.comp_hom_hom, ← MonObj.pow_comp]
        congr 1
        change _ = ((CommGroupScheme.groupHom (e • ν)) ^ N).hom.hom
        rw [Grp.Hom.hom_pow, Mon.Hom.hom_pow]
      rw [hpow] at hyN
      have hzero : CommGroupScheme.groupHom (N • e • ν) =
          CommGroupScheme.groupHom (0 : Gm (Spec (CommRingCat.of F)) ⟶ A) := by
        apply Grp.hom_ext
        apply (cancel_mono (k ≫ CL.rIncl ≫ CL.incl).hom.hom).1
        rw [hyN]
        exact (MonObj.one_comp _).symm
      have hzero' : (N * e) • ν = 0 := by
        rw [mul_smul]
        exact hzero
      exact hA.cocharacter_eq_zero_of_nsmul_eq_zero (Nat.mul_pos hNpos he) hzero'
    rw [cocharacterMapReal, LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hinjτ

end Langlands.Endoscopy.Weighted
