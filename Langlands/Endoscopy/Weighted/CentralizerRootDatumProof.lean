import Langlands.Endoscopy.Weighted.CentralizerArrangementInputs
import Langlands.Endoscopy.Weighted.CentralizerInclusion
import Langlands.Endoscopy.Weighted.LeviFaceCocharacters
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.Rational.LeviSplitComponentProof
import Langlands.GroupScheme.Rational.LeviSplitComponentRootDatumProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.CocharacterMaximalSplitTorusProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.SplitCentralDirectionsConstruction
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.RootSupportFiniteness
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Lie.Functoriality
import Mathlib.Algebra.Module.Submodule.Union

/-!
# The relative root datum of the connected centralizer

This module proves `CentralizerRootDatumStatement` (Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.3, p. 142). For a prime-to-`p` point with connected centralizer
`D`, a model in good position and a Levi subgroup `R` of `D`, a maximal split torus `A₀` of `D`
through a cocharacter `ψ` with centralizer `R` carries the relative root datum; the split
component `A_R` of `R` factors through `A₀`, its real cocharacters form the flat of a generic
point of `𝔞_R`, and every torus `A_M̃` of `M̃` maps to `A_R` compatibly with the maps to `M`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace FixedLeviCentralizerProof

/-- Two points whose images under a homomorphism that is a monomorphism of schemes commute
commute themselves. -/
theorem commute_of_comp_mono {S : Scheme.{u}} {H G : GroupScheme S} (f : H ⟶ G)
    [Mono f.hom.hom] {U : Over S} {x y : U ⟶ H.X}
    (h : Commute (x ≫ f.hom.hom) (y ≫ f.hom.hom)) : Commute x y := by
  change x * y = y * x
  apply (cancel_mono f.hom.hom).1
  rw [MonObj.mul_comp, MonObj.mul_comp]
  exact h.eq

section Field

variable {F : Type u} [Field F]

namespace LeviTorusData

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G} {δ : G ⟶ G}
  {θ : rationalPoints M ≃* rationalPoints M}

/-- The torus of a `LeviTorusData` for `m : M ⟶ G` is central in `M`: in `G`, every point of
`M` commutes with every point of the torus. -/
theorem commute_comp (L : LeviTorusData i m δ θ) {U : Over (Spec (CommRingCat.of F))}
    (y : U ⟶ M.X) (z : U ⟶ L.torus.X) :
    Commute (y ≫ m.hom.hom) (z ≫ (L.fM ≫ m).hom.hom) := by
  have hy : y ≫ m.hom.hom ∈
      (torusCentralizer (CommGroupScheme.groupHom L.f ≫ i)).carrier U := by
    rw [← L.centralizer.2]
    exact SubgroupFunctor.mem_range.2 ⟨y, rfl⟩
  have h := hy U (𝟙 U) z
  rwa [Category.id_comp, ← L.inLevi] at h

/-- Conjugation by a rational point of `M` fixes the torus of a `LeviTorusData` for
`m : M ⟶ G`. -/
theorem comp_innerIso (L : LeviTorusData i m δ θ) (x : rationalPoints M) :
    (L.fM ≫ m) ≫ (G.innerIso (rationalPoints.map m x)).hom = L.fM ≫ m := by
  have hx : rationalPoints.map m x ∈
      (torusCentralizer (CommGroupScheme.groupHom L.f ≫ i)).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of F)))) := by
    rw [← L.centralizer.2]
    exact SubgroupFunctor.mem_range.2 ⟨x, rfl⟩
  rw [L.inLevi]
  exact (mem_torusCentralizer_base_iff _ _).1 hx

end LeviTorusData

end Field

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H}

namespace CentralizerPoint

variable (P : CentralizerPoint T i j)

attribute [instance] mono_incl

/-- A homomorphism with connected source into `G` that is fixed by `Ad(η)` factors through the
connected centralizer `D`. -/
theorem exists_lift_of_comp_adjoint {K : GroupScheme (Spec (CommRingCat.of F))}
    [ConnectedSpace K.X.left] (g : K ⟶ G) (hg : g ≫ P.adjoint.hom = g) :
    ∃ g' : K ⟶ P.D, g' ≫ P.incl = g := by
  have hle : SubgroupFunctor.range g ≤
      endomorphismFixedSubgroup (T.δ ≪≫ G.innerIso (rationalPoints.map m P.x)).hom := by
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    change (y ≫ g.hom.hom) ≫ P.adjoint.hom.hom.hom = y ≫ g.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hg]
  obtain ⟨g', hg'⟩ := exists_lift_of_isOpenImmersion (identityComponentι P.fixed)
    (P.represents.liftOfLE g hle)
  refine ⟨g', ?_⟩
  unfold incl
  rw [← Category.assoc, hg']
  exact P.represents.liftOfLE_comp _ _

end CentralizerPoint

/-- The torus `A_M̃` of a `LeviTorusData` for `m` lies in the connected centralizer `D`: it is
fixed by `δ` and commutes with the point `x` of `M`. -/
theorem LeviTorusData.exists_lift_centralizer (P : CentralizerPoint T i j)
    {A₀' : CommGroupScheme (Spec (CommRingCat.of F))} {i' : A₀'.toGrp ⟶ G}
    (L' : LeviTorusData i' m T.δ.hom T.leviAction) :
    ∃ a : L'.torus.toGrp ⟶ P.D, a ≫ P.incl = L'.fM ≫ m := by
  have : ConnectedSpace L'.torus.toGrp.X.left := L'.split.connectedSpace
  apply P.exists_lift_of_comp_adjoint
  have hδ : (L'.fM ≫ m) ≫ T.δ.hom = L'.fM ≫ m := by
    rw [L'.inLevi, Category.assoc, L'.fixed]
  change (L'.fM ≫ m) ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom = L'.fM ≫ m
  rw [← Category.assoc, hδ]
  exact L'.comp_innerIso P.x

/-- **The relative root datum of the connected centralizer** (Waldspurger §4.3, p. 142). A
maximal split torus `t : A₀ ⟶ D` through a cocharacter whose centralizer is `R`, the split
component `A_R` of `R` as a `LeviTorusData` through `t`, a homomorphism `A_M̃ ⟶ A_R` over `M`,
and a point of `𝔞_R` whose flat is `𝔞_R`. -/
theorem centralizerRootDatum : CentralizerRootDatumStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A₀' i' L'
  have hD : IsConnectedReductive P.D := C.isConnectedReductive
  have : Smooth P.D.X.hom := hD.smooth
  have : ConnectedSpace P.D.X.left := hD.connectedSpace
  have hpar := isParabolicSubgroup_of_relative hD L.isParabolic
  have hlp : IsClosedSubgroup (L.l ≫ L.p) :=
    L.isLevi.isClosedSubgroup.comp hpar.isClosedSubgroup
  have : Mono (L.l ≫ L.p).hom.hom := hlp.mono_overHom
  obtain ⟨ψ, -, hψZ⟩ := exists_cocharacter_of_relative hD L.isParabolic L.isLevi
  obtain ⟨T₁, t, c0, ht, hc0⟩ := cocharacterMaximalSplitTorus F P.D ψ
  have hrep : (Dynamic.centralizer (CommGroupScheme.groupHom c0 ≫ t)).IsRepresentedBy
      (L.l ≫ L.p) := ⟨inferInstance, by rw [hc0, hψZ]⟩
  obtain ⟨hR, hAM⟩ := leviSplitComponentStatement F P.D hD T₁ t ht c0 L.R (L.l ≫ L.p) hlp hrep
  obtain ⟨⟨AG, iG, hiG⟩, -⟩ := splitComponentStatement F P.D hD
  obtain ⟨AR, iM, -, g, hiM, -, hg, -⟩ := hAM AG iG hiG
  have hT₁ : IsSplitTorus T₁.toGrp := ht.1.1
  have : Mono t.hom.hom.left := ht.isSplitSubtorus.mono
  have : Smooth L.R.X.hom := hR.smooth
  have : IsAffine L.R.X.left := isAffine_of_isAffineHom L.R.X.hom
  have hfin := finiteType_coordinateAlgebra L.R
  -- `ψ` lies in `R` and is central there, so it factors through `A_R`.
  have hψle : SubgroupFunctor.range ψ ≤ Dynamic.centralizer (CommGroupScheme.groupHom c0 ≫ t) := by
    rw [hc0]
    exact range_le_centralizer ψ
  have hψR : hrep.liftOfLE ψ hψle ≫ L.l ≫ L.p = ψ := hrep.liftOfLE_comp _ _
  have hcen : IsCentral (hrep.liftOfLE ψ hψle) := by
    apply isCentral_of_range_le_centralizer (L.l ≫ L.p)
    rw [hψR, ← hψZ]
  obtain ⟨D', π, i'', hi'', hπ, hc⟩ :=
    IsSplitTorus.exists_factor_isSplitSubtorus' isSplitTorus_gm (hrep.liftOfLE ψ hψle)
  have hcS : IsCentralSplitTorus i'' := ⟨hi'', hc hcen⟩
  have hl : hiM.lift hfin hcS ≫ iM = i'' := hiM.lift_comp hfin hcS
  have hψA : (π ≫ hiM.lift hfin hcS) ≫ iM ≫ L.l ≫ L.p = ψ := by
    rw [Category.assoc, reassoc_of% hl, ← Category.assoc, hπ, hψR]
  -- The centralizer of `A_R` in `D` is `R`.
  have hcentR : torusCentralizer (iM ≫ L.l ≫ L.p) = SubgroupFunctor.range (L.l ≫ L.p) := by
    apply le_antisymm
    · rw [hψZ, ← hψA]
      exact torusCentralizer_le_dynamicCentralizer _ _
    · intro V x hx
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
      intro W a z
      have h1 := commute_comp_hom (L.l ≫ L.p)
        (commute_of_mem_center (hiM.1.2 W z) (a ≫ y)).symm
      simpa only [Category.assoc, Grp.comp_hom_hom] using h1
  obtain ⟨hinj, hfi⟩ := characterRestriction F L.R hR AR iM hiM
  let L₀ : LeviTorusData t (L.l ≫ L.p) (𝟙 P.D) (MulEquiv.refl _) :=
    { torus := AR
      split := hiM.1.1.1
      f := Additive.ofMul g
      fM := iM
      inLevi := hg.symm
      fixed := by rw [Category.comp_id]
      centralizer := ⟨inferInstance, by
        change _ = torusCentralizer (g ≫ t)
        rw [hg, hcentR]⟩
      injective := fun χ χ' h => Subtype.ext (hinj h)
      finiteIndex := fun ψ' => by
        refine ⟨(characterRestrict iM).range.index, Nat.pos_of_ne_zero hfi.index_ne_zero, ?_⟩
        obtain ⟨χ, hχ⟩ := AddMonoidHom.mem_range.1
          (AddSubgroup.nsmul_index_mem (characterRestrict iM).range
            (show rationalCharacters AR.toGrp from ψ'))
        exact ⟨⟨χ, fun _ => rfl⟩, hχ⟩ }
  -- The torus `A_M̃` lies in `D`, centralizes `T*`, hence lies in `T* ⊆ R` and is central in `R`.
  have : Mono m.hom.hom := L'.centralizer.1
  obtain ⟨aD, haD⟩ := L'.exists_lift_centralizer P
  have hTmax := maximalTorusCentralizer F P.D hD C.torus C.t C.maximal.1
  have : Mono C.t.hom.hom := C.maximal.1.2.1.mono_overHom
  have hrepT : (SubgroupFunctor.range C.t).IsRepresentedBy C.t := ⟨inferInstance, rfl⟩
  have haDle : SubgroupFunctor.range aD ≤ SubgroupFunctor.range C.t := by
    rw [← hTmax]
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    intro W a z
    apply commute_of_comp_mono P.incl
    have h1 := (L'.commute_comp (z ≫ C.tM.hom.hom) (a ≫ y)).symm
    have e1 : (a ≫ y ≫ aD.hom.hom) ≫ P.incl.hom.hom = (a ≫ y) ≫ (L'.fM ≫ m).hom.hom := by
      rw [← haD]
      simp only [Category.assoc, Grp.comp_hom_hom]
    have e2 : (z ≫ C.t.hom.hom) ≫ P.incl.hom.hom = (z ≫ C.tM.hom.hom) ≫ m.hom.hom := by
      have := congrArg (fun φ => z ≫ φ.hom.hom) C.inLevi
      simpa only [Category.assoc, Grp.comp_hom_hom] using this
    rw [e1, e2]
    exact h1
  have hbt : hrepT.liftOfLE aD haDle ≫ C.t = aD := hrepT.liftOfLE_comp _ _
  have haR : hrepT.liftOfLE aD haDle ≫ L.tR ≫ L.l ≫ L.p ≫ P.incl = L'.fM ≫ m := by
    rw [reassoc_of% L.torus, reassoc_of% hbt, haD]
  have : Mono (L.l ≫ L.p ≫ P.incl).hom.hom := by
    rw [← Category.assoc]
    exact (inferInstance : Mono ((L.l ≫ L.p).hom.hom ≫ P.incl.hom.hom))
  have hcR : IsCentral (hrepT.liftOfLE aD haDle ≫ L.tR) := by
    intro V x W a h
    apply commute_of_comp_mono (L.l ≫ L.p ≫ P.incl)
    have h1 := (L'.commute_comp (h ≫ L.rM.hom.hom) (a ≫ x)).symm
    have e1 : (a ≫ x ≫ (hrepT.liftOfLE aD haDle ≫ L.tR).hom.hom) ≫
        (L.l ≫ L.p ≫ P.incl).hom.hom = (a ≫ x) ≫ (L'.fM ≫ m).hom.hom := by
      rw [← haR]
      simp only [Category.assoc, Grp.comp_hom_hom]
    have e2 : h ≫ (L.l ≫ L.p ≫ P.incl).hom.hom = (h ≫ L.rM.hom.hom) ≫ m.hom.hom := by
      rw [L.inLevi]
      simp only [Category.assoc, Grp.comp_hom_hom]
    rw [e1, e2]
    exact h1
  obtain ⟨D₃, π₃, i₃, hi₃, hπ₃, hc₃⟩ :=
    L'.split.exists_factor_isSplitSubtorus' (hrepT.liftOfLE aD haDle ≫ L.tR)
  have hcS₃ : IsCentralSplitTorus i₃ := ⟨hi₃, hc₃ hcR⟩
  have hl₃ : hiM.lift hfin hcS₃ ≫ iM = i₃ := hiM.lift_comp hfin hcS₃
  have hfac : CommGroupScheme.groupHom (Additive.ofMul (π₃ ≫ hiM.lift hfin hcS₃) :
      L'.torus ⟶ AR) ≫ iM ≫ L.rM = L'.fM := by
    apply cancel_mono_hom m
    change (π₃ ≫ hiM.lift hfin hcS₃) ≫ iM ≫ L.rM ≫ m = L'.fM ≫ m
    rw [← L.inLevi, Category.assoc, reassoc_of% hl₃, reassoc_of% hπ₃, haR]
  -- The maximal split torus `T₁` of `D` lies in `R`.
  have htZ : SubgroupFunctor.range t ≤ Dynamic.centralizer (CommGroupScheme.groupHom c0 ≫ t) := by
    refine le_trans ?_ (torusCentralizer_le_dynamicCentralizer t _)
    intro V x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    intro W a z
    rw [← Category.assoc]
    exact commute_comp t _ _
  have hs : hrep.liftOfLE t htZ ≫ L.l ≫ L.p = t := hrep.liftOfLE_comp _ _
  have : Mono (hrep.liftOfLE t htZ).hom.hom.left := by
    have h : (hrep.liftOfLE t htZ).hom.hom.left ≫ (L.l ≫ L.p).hom.hom.left = t.hom.hom.left :=
      congrArg (fun φ : T₁.toGrp ⟶ P.D => φ.hom.hom.left) hs
    exact mono_of_mono_fac h
  let g' : AR ⟶ T₁ := Additive.ofMul g
  have hgs : CommGroupScheme.groupHom g' ≫ hrep.liftOfLE t htZ = iM := by
    apply cancel_mono_hom (L.l ≫ L.p)
    rw [Category.assoc, hs]
    exact hg
  have : Mono iM.hom.hom.left := hiM.1.1.mono
  have : Mono (CommGroupScheme.groupHom g').hom.hom.left := by
    have h : (CommGroupScheme.groupHom g').hom.hom.left ≫ (hrep.liftOfLE t htZ).hom.hom.left =
        iM.hom.hom.left :=
      congrArg (fun φ : AR.toGrp ⟶ L.R => φ.hom.hom.left) hgs
    exact mono_of_mono_fac h
  have : ConnectedSpace L.R.X.left := hR.connectedSpace
  have hrange := hiM.range_cocharacterMapReal_eq_relativeCentralDirections
    rootAnnihilatorCentrality hT₁ g' (i := hrep.liftOfLE t htZ) hgs
  have hS : LinearMap.range (cocharacterMapReal g') = rootAnnihilator T₁ {α | α ∈ relativeRoots t ∧
      ∀ x : V AR, eval T₁ α (cocharacterMapReal g' x) = 0} := by
    rw [hrange]
    apply le_antisymm
    · intro v hv
      rw [mem_rootAnnihilator]
      rintro c ⟨-, hc⟩
      rw [← hrange] at hv
      obtain ⟨x, rfl⟩ := hv
      exact hc x
    · intro v hv
      rw [mem_rootAnnihilator] at hv
      rw [mem_relativeCentralDirections]
      intro c hc
      apply hv
      refine ⟨?_, ?_⟩
      · have h := roots_subset_comp (L.l ≫ L.p) (hrep.liftOfLE t htZ) hc
        rwa [hs] at h
      · intro x
        have h0 := root_restrict_eq_zero_of_isCentral (hrep.liftOfLE t htZ) g' hiM.1.1.1
          (by rw [hgs]; exact hiM.1.2) hc
        rw [eval_cocharacterMapReal_apply, h0, eval_eq_pair, TensorProduct.tmul_zero, map_zero]
        rfl
  -- A generic point of `𝔞_R` is killed exactly by the roots vanishing on `𝔞_R`.
  have hfinR := (hT₁.finite_relativeRoots t).subset
    (show {α | α ∈ relativeRoots t ∧ ¬ ∀ x : V AR, eval T₁ α (cocharacterMapReal g' x) = 0} ⊆
      relativeRoots t from fun α hα => hα.1)
  have : Finite {α | α ∈ relativeRoots t ∧
      ¬ ∀ x : V AR, eval T₁ α (cocharacterMapReal g' x) = 0} := hfinR.to_subtype
  obtain ⟨h₀, hh₀, hgen⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (K := ℝ) (LinearMap.range (cocharacterMapReal g'))
    (fun α : {α | α ∈ relativeRoots t ∧
      ¬ ∀ x : V AR, eval T₁ α (cocharacterMapReal g' x) = 0} => eval T₁ α.1)
    (fun α => by
      obtain ⟨x, hx⟩ := not_forall.1 α.2.2
      exact ⟨_, ⟨x, rfl⟩, hx⟩)
  have hflat : L₀.space = rootFlat t h₀ := by
    change LinearMap.range (cocharacterMapReal g') = _
    rw [hS, rootFlat]
    congr 1
    ext α
    constructor
    · rintro ⟨hα, hv⟩
      obtain ⟨x, rfl⟩ := hh₀
      exact ⟨hα, hv x⟩
    · rintro ⟨hα, h0⟩
      refine ⟨hα, ?_⟩
      by_contra hne
      exact hgen ⟨α, hα, hne⟩ h0
  have : Mono t.hom.hom := ht.isSplitSubtorus.2.mono_overHom
  have : Mono (t ≫ P.incl).hom.hom := (inferInstance : Mono (t.hom.hom ≫ P.incl.hom.hom))
  obtain ⟨Dr, -⟩ := relativeRootReflectionExistence F P.D hD T₁ t ht
  exact ⟨T₁, t, hT₁, inferInstance, inferInstance, hT₁.finite_relativeRoots t, ⟨Dr⟩, L₀,
    Additive.ofMul (π₃ ≫ hiM.lift hfin hcS₃), h₀, hfac, hflat⟩

end Langlands.Endoscopy.Weighted
