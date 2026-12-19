import Langlands.Endoscopy.Weighted.TwistedRootFlat
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.GroupScheme.Rational.FixedGenericCocharacter
import Langlands.GroupScheme.Rational.StandardLeviStandardFamiliesProof
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Rational.GenericCentralizerReduction
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.MaximalSplitTorusCentralizer
import Langlands.GroupScheme.Rational.CentralTorusFixedness
import Langlands.GroupScheme.Rational.LeviSplitComponentRootDatumProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.RelativeLevi.ParabolicBaseChange
import Langlands.GroupScheme.RelativeLevi.ModuliFunctor
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # The relative root datum of the twisted group with the torus `A_M̃` as a flat -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.RealTorusSpace FixedLeviCentralizerProof

universe u

namespace TwistedRootDatum

/-- The centralizer of a generic cocharacter of a split torus is the centralizer of the
torus. -/
theorem dynamicCentralizer_eq_torusCentralizer {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [IsAffineHom G.X.hom]
    [ConnectedSpace G.X.left] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
    (hν : IsGenericCocharacter i ν) :
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ i) = torusCentralizer i := by
  refine le_antisymm ?_ (torusCentralizer_le_dynamicCentralizer i _)
  refine le_torusCentralizer_of_le_dynamicCentralizer hT i fun c => ?_
  refine dynamicCentralizer_le_of_weightSpace_zero_le dynamicSmooth dynamicConnected dynamicLie
    lieSubgroupEquality _ _ ?_ ?_
  · exact (SubgroupFunctor.range_comp_le _ i).trans
      ((range_le_torusCentralizer i).trans (torusCentralizer_le_dynamicCentralizer i _))
  · rw [map_zero, weightSpace_zero_genericCocharacter hT i ν hν]
    simpa only [Limits.comp_zero] using weightSpace_le_comp c i 0

/-- On a central homomorphism into `M`, the twist `δ` followed by conjugation by a point of `M`
acts through `δM`. -/
theorem comp_twist_of_isCentral {S : Scheme.{u}} {G M H : GroupScheme S} {m : M ⟶ G}
    {δ : G ≅ G} {δM : M ≅ M} (hpres : m ≫ δ.hom = δM.hom ≫ m)
    (g : Over.mk (𝟙 S) ⟶ M.X) {ψ : H ⟶ M} (hψ : IsCentral ψ) :
    ψ ≫ m ≫ δ.hom ≫ (G.innerIso (g ≫ m.hom.hom)).hom = ψ ≫ δM.hom ≫ m := by
  have h1 : (ψ ≫ δM.hom) ≫ (M.innerIso g).hom = ψ ≫ δM.hom :=
    (hψ.comp_iso δM).comp_innerIso_hom g
  calc ψ ≫ m ≫ δ.hom ≫ (G.innerIso (g ≫ m.hom.hom)).hom
      = ψ ≫ (m ≫ δ.hom) ≫ (G.innerIso (g ≫ m.hom.hom)).hom := by
        simp only [Category.assoc]
    _ = ((ψ ≫ δM.hom) ≫ (M.innerIso g).hom) ≫ m := by
        rw [hpres, Category.assoc, ← innerIso_hom_comp m g]
        simp only [Category.assoc]
    _ = ψ ≫ δM.hom ≫ m := by rw [h1, Category.assoc]

/-- Cocharacters of a torus with a monomorphism to a group are determined by their images. -/
theorem cocharacter_cancel {k : Type u} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    (s : S.toGrp ⟶ G) [Mono s.hom.hom.left] {ν ν' : cocharacterLattice S}
    (h : CommGroupScheme.groupHom ν ≫ s = CommGroupScheme.groupHom ν' ≫ s) : ν = ν' := by
  have : Mono s.hom.hom := Over.mono_of_mono_left _
  exact cancel_mono_hom s h

open FixedSubtorusReflection SplitSubtorusRetract in
/-- **The relative root datum of `G̃` from a twisted central torus of `M`.** Let `m : M → G` be a
connected reductive closed subgroup of a connected reductive group, `δ` an automorphism of `G`
restricting to `δM` on `M`, and `fM : A → M` a central split torus fixed by `δM`, whose
centralizer in `G` is `M` and which receives a positive multiple of every `δM`-fixed central
cocharacter of `M`. If every factorization of `fM ≫ m` through a torus `i : A₀ → G` yields
`LeviTorusData` with real cocharacter space that of `A`, then the conclusion of
`TwistedRootDatumStatement` holds for `m` and `δ`. -/
theorem twistedRootDatum_of_twistedComponent
    {F : Type u} [Field F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (hG : IsConnectedReductive G) (hM : IsConnectedReductive M)
    (m : M ⟶ G) (hm : IsClosedSubgroup m)
    (δ : G ≅ G) (δM : M ≅ M) (hpres : m ≫ δ.hom = δM.hom ≫ m)
    (θ : rationalPoints M ≃* rationalPoints M)
    {A : CommGroupScheme (Spec (CommRingCat.of F))} (hA : IsSplitTorus A.toGrp)
    (fM : A.toGrp ⟶ M) (hfc : IsCentral fM) (hfix : fM ≫ δM.hom = fM)
    (hZ : (torusCentralizer (fM ≫ m)).IsRepresentedBy m)
    (hmax : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (s : S.toGrp ⟶ M)
      (ν : cocharacterLattice S), IsCentral (CommGroupScheme.groupHom ν ≫ s) →
      CommGroupScheme.groupHom ν ≫ s ≫ δM.hom = CommGroupScheme.groupHom ν ≫ s →
      ∃ n : ℕ, 0 < n ∧ ∃ w : cocharacterLattice A,
        CommGroupScheme.groupHom w ≫ fM = CommGroupScheme.groupHom (n • ν) ≫ s)
    (mk : ∀ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i : A₀.toGrp ⟶ G) (f : A ⟶ A₀),
      CommGroupScheme.groupHom f ≫ i = fM ≫ m →
      ∃ L : LeviTorusData i m δ.hom θ, L.space = LinearMap.range (cocharacterMapReal f)) :
    ∃ (A₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i : A₀.toGrp ⟶ G)
      (_ : IsSplitTorus A₀.toGrp) (hi : Mono i.hom.hom.left),
      (relativeRoots i).Finite ∧ Nonempty (haveI := hi; RelativeRootReflectionData i) ∧
      ∃ (L : LeviTorusData i m δ.hom θ) (h₀ : V A₀), L.space = rootFlat i h₀ := by
  classical
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : Smooth M.X.hom := hM.smooth
  have : ConnectedSpace M.X.left := hM.connectedSpace
  have : Mono m.hom.hom := hm.mono_overHom
  -- A maximal split torus `s` of `M`, through which `A` factors; it is maximal split in `G`.
  obtain ⟨S, s, hs⟩ := exists_maximalSplitTorus M
  have hS : IsSplitTorus S.toGrp := hs.isSplitSubtorus.1
  have : Mono s.hom.hom.left := hs.isSplitSubtorus.mono
  obtain ⟨f₁, hf₁⟩ := hs.exists_factor_of_commute hA fM
    (fun U x y => hfc.commute_values s U x y)
  have hZ' : torusCentralizer (s ≫ m) ≤ SubgroupFunctor.range m := by
    rw [hZ.2, ← hf₁, Category.assoc]
    exact torusCentralizer_le_torusCentralizer_comp f₁ (s ≫ m)
  have hsG : IsMaximalSplitTorus (s ≫ m) := hs.comp_of_torusCentralizer_le_range hm hZ'
  have : Mono (s ≫ m).hom.hom.left := hsG.isSplitSubtorus.mono
  -- The twisted automorphism `σ = δ ∘ Ad(g)` normalizing `s ≫ m`.
  obtain ⟨g, σS, hσM, z₁, hz₁, hz₁gen⟩ := exists_twist_fixed_generic hM hs δM
  let σ : G ≅ G := δ ≪≫ G.innerIso (g ≫ m.hom.hom)
  have hcent : ∀ {H : GroupScheme (Spec (CommRingCat.of F))} (ψ : H ⟶ M), IsCentral ψ →
      ψ ≫ m ≫ σ.hom = ψ ≫ δM.hom ≫ m := fun ψ hψ => comp_twist_of_isCentral hpres g hψ
  have hσ : (s ≫ m) ≫ σ.hom = CommGroupScheme.groupHom σS.hom ≫ s ≫ m := by
    have h := congrArg (· ≫ m) hσM
    simp only [Category.assoc] at h
    change (s ≫ m) ≫ δ.hom ≫ (G.innerIso (g ≫ m.hom.hom)).hom = _
    rw [← h, innerIso_hom_comp m g, Category.assoc, ← Category.assoc m δ.hom, hpres,
      Category.assoc]
  -- The sublattice of `σS`-fixed cocharacters and the corresponding split subtorus `A₀`.
  obtain ⟨_, _⟩ := IsSplitTorus.free_finite_cocharacterLattice hS
  let φ : cocharacterLattice S →ₗ[ℤ] cocharacterLattice S :=
    { toFun := fun ν => ν ≫ σS.hom - ν
      map_add' := fun a b => by
        simp only [Preadditive.add_comp]
        abel
      map_smul' := fun n a => by
        simp only [Preadditive.zsmul_comp, RingHom.id_apply, smul_sub] }
  have hL : ∀ ν, ν ∈ LinearMap.ker φ ↔ ν ≫ σS.hom = ν := fun ν => by
    rw [LinearMap.mem_ker]
    exact sub_eq_zero
  obtain ⟨π, hπ⟩ := exists_retraction_ker φ
  let R := hS.splitSubtorusRetract (LinearMap.ker φ) π hπ
  -- `A` factors through `A₀`.
  let f' : A ⟶ S := Additive.ofMul f₁
  have hf' : CommGroupScheme.groupHom f' = f₁ := rfl
  have hfL : ∀ x : cocharacterLattice A, x ≫ f' ∈ LinearMap.ker φ := by
    intro x
    rw [hL]
    apply cocharacter_cancel (s ≫ m)
    have h1 := hcent (CommGroupScheme.groupHom x ≫ fM) (hfc.comp _)
    have h2 : CommGroupScheme.groupHom (x ≫ f' ≫ σS.hom) ≫ s ≫ m =
        CommGroupScheme.groupHom x ≫ fM ≫ m ≫ σ.hom := by
      change CommGroupScheme.groupHom x ≫ f₁ ≫ CommGroupScheme.groupHom σS.hom ≫ s ≫ m = _
      rw [← hσ, ← hf₁]
      simp only [Category.assoc]
    simp only [Category.assoc] at h1
    rw [Category.assoc, h2, h1, ← Category.assoc fM, hfix]
    change _ = CommGroupScheme.groupHom x ≫ f₁ ≫ s ≫ m
    rw [← Category.assoc f₁, hf₁]
  let f : A ⟶ R.torus := f' ≫ R.retraction
  have hfR : f ≫ R.hom = f' := R.retraction_hom_of_cocharacters hA f' hfL
  let a : R.torus.toGrp ⟶ M := CommGroupScheme.groupHom R.hom ≫ s
  have hfa : CommGroupScheme.groupHom f ≫ a = fM := by
    change CommGroupScheme.groupHom (f ≫ R.hom) ≫ s = fM
    rw [hfR]
    exact hf₁
  -- Every root of `s ≫ m` pairs nontrivially with a fixed cocharacter.
  obtain ⟨ζA, hζA⟩ := hA.exists_genericCocharacter (fM ≫ m)
  have hζ : (Dynamic.centralizer (CommGroupScheme.groupHom (ζA ≫ f') ≫ (s ≫ m))).IsRepresentedBy
      m := by
    have e : CommGroupScheme.groupHom (ζA ≫ f') ≫ (s ≫ m) =
        CommGroupScheme.groupHom ζA ≫ fM ≫ m := by
      change CommGroupScheme.groupHom ζA ≫ f₁ ≫ s ≫ m = _
      rw [← Category.assoc f₁, hf₁]
    rw [e, dynamicCentralizer_eq_torusCentralizer hA (fM ≫ m) ζA hζA]
    exact hZ
  have hroots := relativeRoots_centralizer_factor dynamicLie (s ≫ m) s m rfl (ζA ≫ f') hζ
  have hgen : ∀ α ∈ relativeRoots (s ≫ m), ∃ ν ∈ LinearMap.ker φ,
      latticePairing S α ν ≠ 0 := by
    intro α hα
    by_cases h0 : latticePairing S α (ζA ≫ f') = 0
    · have hαM : α ∈ relativeRoots s := by
        rw [hroots]
        exact ⟨hα, h0⟩
      exact ⟨z₁, (hL z₁).2 hz₁, hz₁gen α hαM⟩
    · exact ⟨ζA ≫ f', hfL ζA, h0⟩
  -- Reflection data for `A₀`.
  obtain ⟨hj, hfin, ⟨D⟩⟩ := fixedSubtorus_reflectionData hG hsG σ σS hσ hL R hgen
  -- `LeviTorusData` for `A` through `A₀`.
  have hfi : CommGroupScheme.groupHom f ≫ (CommGroupScheme.groupHom R.hom ≫ (s ≫ m)) =
      fM ≫ m := by
    rw [← hfa]
    simp only [a, Category.assoc]
  obtain ⟨Lt, hLt⟩ := mk R.torus _ f hfi
  -- The flat.
  have hfin' : (relativeRoots (a ≫ m)).Finite := by
    simpa only [a, Category.assoc] using hfin
  have hc : IsCentral (CommGroupScheme.groupHom f ≫ a) := by
    rw [hfa]
    exact hfc
  have hcentA : ∀ ν : cocharacterLattice R.torus, IsCentral (CommGroupScheme.groupHom ν ≫ a) →
      ∃ n : ℕ, 0 < n ∧ ∃ w : cocharacterLattice A, w ≫ f = n • ν := by
    intro ν hν
    have hνc : IsCentral (CommGroupScheme.groupHom (ν ≫ R.hom) ≫ s) := by
      change IsCentral (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom R.hom ≫ s)
      exact hν
    have hνL : (ν ≫ R.hom) ≫ σS.hom = ν ≫ R.hom := (hL _).1 (R.cocharacter_mem ν)
    have hνfix : CommGroupScheme.groupHom (ν ≫ R.hom) ≫ s ≫ δM.hom =
        CommGroupScheme.groupHom (ν ≫ R.hom) ≫ s := by
      apply cancel_mono_hom m
      have h1 := hcent _ hνc
      simp only [Category.assoc] at h1 ⊢
      rw [← h1, ← Category.assoc s m, hσ]
      change CommGroupScheme.groupHom ((ν ≫ R.hom) ≫ σS.hom) ≫ s ≫ m = _
      rw [hνL]
    obtain ⟨n, hn, w, hw⟩ := hmax S s (ν ≫ R.hom) hνc hνfix
    refine ⟨n, hn, w, R.cocharacter_injective ?_⟩
    change (w ≫ f) ≫ R.hom = (n • ν) ≫ R.hom
    rw [Category.assoc, hfR, Preadditive.nsmul_comp]
    apply cocharacter_cancel s
    rw [← hw]
    change CommGroupScheme.groupHom w ≫ f₁ ≫ s = _
    rw [hf₁]
  obtain ⟨h₀, hflat⟩ := exists_rootFlat_eq_range m R.isSplit hA a hfin' f hc hcentA
  refine ⟨R.torus, CommGroupScheme.groupHom R.hom ≫ (s ≫ m), R.isSplit, hj, hfin, ⟨D⟩, Lt, h₀,
    ?_⟩
  rw [hLt, hflat]
  simp only [a, Category.assoc]

end TwistedRootDatum

open scoped ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology TwistedRootDatum

attribute [local instance] twistedHeightTopology

universe v

/-- **The relative root datum of `G̃`** (Waldspurger 2009, §2.1 and p. 137): proof of
`TwistedRootDatumStatement`. -/
theorem twistedRootDatum : TwistedRootDatumStatement.{u, v} := by
  intro F _ _ _ _ G M _ _ X B U m T
  obtain ⟨S⟩ := T.nonempty_twistedSplitComponent
  refine twistedRootDatum_of_twistedComponent T.isConnectedReductive_ambient
    T.isConnectedReductive_levi m T.isClosedSubgroup_hom T.δ T.δM T.preserves T.leviAction
    S.split S.fM S.central S.fM_comp_δM S.centralizer ?_ ?_
  · intro S' s ν hνc hνδ
    have h : (CommGroupScheme.groupHom ν ≫ s) ≫ m ≫ T.δ.hom =
        (CommGroupScheme.groupHom ν ≫ s) ≫ m := by
      rw [T.preserves, ← Category.assoc, Category.assoc _ s, hνδ]
    obtain ⟨c, hc⟩ := S.factor _ hνc h
    exact ⟨1, one_pos, c, by rw [one_smul]; exact hc⟩
  · intro A₀ i f hf
    exact ⟨S.toLeviTorusData i f hf, rfl⟩

end Langlands.Endoscopy.Weighted
