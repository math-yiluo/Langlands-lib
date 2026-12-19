import Langlands.Endoscopy.Weighted.CentralizerPositivityReduction
import Langlands.GroupScheme.Derived.KernelAnnihilation
import Langlands.GroupScheme.Derived.DynamicRootContainment
import Langlands.GroupScheme.Rational.RelativeWeylRootKernel
import Langlands.Geometry.Building.RealTorusSpace
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.SplitComponentCocharacters
import Langlands.GroupScheme.Rational.CharacterRestrictionFiniteIndex
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.LinearAlgebra.GMFamilyRootGeometry
import Langlands.LinearAlgebra.GMFamilyLeviRootBasis
import Langlands.GroupScheme.Rational.RelativeCentralDirections
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.Endoscopy.Weighted.CentralizerWall
import Langlands.Endoscopy.Weighted.CentralizerArrangement
import Mathlib.LinearAlgebra.Charpoly.Basic

/-! # Central components of the heights of unipotent points

For height data `D : TwistedHeightData B U M R a`, a `θ`-fixed character `χ` of the Levi which
is the restriction of a rational character `ψ` of `G` along `D.embedM` pairs to zero with the
height `H_S(n)` of every point `n` on which `ψ` is trivial, provided `ψ` is trivial on `N(S)`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily Plancherel Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {X : Type v} {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {R : Finset E} {a : Submodule ℝ E}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] in
/-- A rational character of `G` is trivial on the rational points of the dynamic unipotent
subgroup `U_G(λ)` of a cocharacter `λ`: these points lie in the derived subgroup. -/
theorem rationalCharacterEval_eq_one_of_mem_unipotent (ψ : rationalCharacters G)
    (lam : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) {u : rationalPoints G}
    (hu : u ∈ (Dynamic.unipotent lam).rationalPoints) :
    rationalCharacterEval ψ u = 1 := by
  have : IsSeparated (Gm (Spec (CommRingCat.of F))).X.hom := by
    have : IsSeparated Gm.overSpecZ.{u}.hom := by
      change IsSeparated (Spec.map _)
      infer_instance
    change IsSeparated (Limits.pullback.snd _ (Gm.toSpecZ _))
    infer_instance
  have h := (mem_range_kernelι_iff ψ.toMul u).mp
    (derivedSubgroup_le_range_kernelι ψ.toMul _ (Dynamic.unipotent_le_derivedSubgroup lam _ hu))
  change Units.map _ (Gm.pointsEquiv _ _ (u ≫ ψ.toMul.hom.hom)) = 1
  rw [h, map_one, map_one]

namespace TwistedHeightData

variable (D : TwistedHeightData B U M R a)

omit [IsAffine M.X.left] in
/-- A rational character of `G` has absolute value one on the integral level `U.K`. -/
theorem abs_rationalCharacterEval_of_mem_level (D : TwistedHeightData B U M R a)
    (ψ : rationalCharacters G) {k : rationalPoints G} (hk : k ∈ U.K) :
    LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval ψ k : F) = 1 := by
  rw [D.level] at hk
  have h := compactSubgroup_le_rationalCommonNormKernel G D.ambient.integralPoints
    (IntegralModel.isCompact_integralPoints_localField D.ambient) hk
  rw [mem_rationalCommonNormKernel] at h
  rw [← rationalNormCharacters_val, rationalNormCharacters_apply, h ψ]
  rfl

/-- **Central components vanish.** Let `χ` be a `θ`-fixed character of the Levi which is the
restriction along `D.embedM` of a rational character `ψ` of `G`. If `ψ` is trivial on `N(S)`
and at `n`, then `⟨χ, H_S(n)⟩ = 0`. -/
theorem pair_height_eq_zero (ψ : rationalCharacters G) (χ : fixedCharacters M D.θ)
    (hχ : ∀ x, rationalCharacterEval χ.val x = rationalCharacterEval ψ (D.embedM x))
    {S : Finset E} (hS : S ∈ parabolics R a)
    (hN : ∀ u ∈ D.N S, rationalCharacterEval ψ u = 1)
    {n : rationalPoints G} (hn : rationalCharacterEval ψ n = 1) :
    D.pair χ (D.height n S) = 0 := by
  obtain ⟨x, u, hu, k, hk, rfl⟩ := D.factor S hS n
  have h := D.height_pair hS hu x hk χ
  have hx : rationalCharacterEval ψ (D.embedM x) = (rationalCharacterEval ψ k)⁻¹ := by
    have := hn
    rw [map_mul, map_mul, hN u hu, one_mul] at this
    exact eq_inv_of_mul_eq_one_left this
  rw [hχ, hx, Units.val_inv_eq_inv_val, map_inv₀,
    D.abs_rationalCharacterEval_of_mem_level ψ hk, inv_one] at h
  exact Real.exp_eq_one_iff _ |>.mp h

end TwistedHeightData

namespace RootRealization

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  (Rr : RootRealization i R)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] in
/-- The restriction to `A₀` of a rational character of `G` is invariant under the action of the
normalizer of `A₀`. -/
theorem latticePairing_torusCharacterRestrict_normalizingAut (n : normalizerPoints i)
    (ψ : rationalCharacters G) (ν : cocharacterLattice A₀) :
    latticePairing A₀ (torusCharacterRestrict i ψ) (ν ≫ (normalizingAut i n).hom) =
      latticePairing A₀ (torusCharacterRestrict i ψ) ν := by
  have hn := isNormalizingPoint_normalizingAut i n
  have h : (normalizingAut i n).hom ≫ torusCharacterRestrict i ψ =
      torusCharacterRestrict i ψ := by
    change Additive.ofMul (CommGroupScheme.groupHom (normalizingAut i n).hom ≫ i ≫ ψ.toMul) =
      Additive.ofMul (i ≫ ψ.toMul)
    congr 1
    rw [← Category.assoc, ← hn, Category.assoc, ψ.comp_innerIso_hom]
  rw [latticePairing_apply, latticePairing_apply, Category.assoc, h]

/-- The linear form on the realized space given by a rational character `ψ` of `G`:
`L_ψ(vector ν) = ⟨ψ ∘ i, ν⟩`. -/
def charFunctional (ψ : rationalCharacters G) : Rr.space →ₗ[ℝ] ℝ :=
  (RealTorusSpace.eval A₀ (torusCharacterRestrict i ψ)).comp Rr.equiv.symm.toLinearMap

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
theorem charFunctional_vector (ψ : rationalCharacters G) (ν : cocharacterLattice A₀) :
    Rr.charFunctional ψ ⟨Rr.vector ν, Rr.vector_mem_space ν⟩ =
      (latticePairing A₀ (torusCharacterRestrict i ψ) ν : ℝ) := by
  have h : Rr.equiv.symm ⟨Rr.vector ν, Rr.vector_mem_space ν⟩ = (1 : ℝ) ⊗ₜ[ℤ] ν :=
    Rr.equiv.symm_apply_eq.mpr rfl
  simp [charFunctional, h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
/-- **Weyl invariance.** Under `RealizesReflections`, the linear form of a rational character of
`G` vanishes at every root of `R` in the realized space. -/
theorem charFunctional_root (hR : Rr.RealizesReflections) (ψ : rationalCharacters G) {α : E}
    (hα : α ∈ R) (hs : α ∈ Rr.space) : Rr.charFunctional ψ ⟨α, hs⟩ = 0 := by
  by_cases hα0 : α = 0
  · have : (⟨α, hs⟩ : Rr.space) = 0 := Subtype.ext hα0
    rw [this, map_zero]
  obtain ⟨n, χ, -, hpair, hn⟩ := Rr.exists_reflection hR hα hs
  obtain ⟨ν, hν⟩ : ∃ ν : cocharacterLattice A₀, ⟪α, Rr.vector ν⟫ ≠ 0 := by
    by_contra h
    exact hα0 (Rr.eq_zero_of_inner_vector hs fun ν => not_not.1 fun h' => h ⟨ν, h'⟩)
  have hαα : ⟪α, α⟫ ≠ 0 := inner_self_ne_zero.mpr hα0
  have hsub : (⟨Rr.vector (ν ≫ (normalizingAut i n).hom), Rr.vector_mem_space _⟩ : Rr.space) =
      ⟨Rr.vector ν, Rr.vector_mem_space ν⟩ -
        ((latticePairing A₀ χ ν : ℝ) * (2 / ⟪α, α⟫)) • ⟨α, hs⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sub, Submodule.coe_smul, hn ν, smul_smul]
  have h := congrArg (Rr.charFunctional ψ) hsub
  rw [map_sub, map_smul, charFunctional_vector, charFunctional_vector,
    latticePairing_torusCharacterRestrict_normalizingAut, smul_eq_mul] at h
  have hc : (latticePairing A₀ χ ν : ℝ) * (2 / ⟪α, α⟫) ≠ 0 :=
    mul_ne_zero (by rw [← hpair ν]; exact hν) (div_ne_zero two_ne_zero hαα)
  have h' : ((latticePairing A₀ χ ν : ℝ) * (2 / ⟪α, α⟫)) * Rr.charFunctional ψ ⟨α, hs⟩ = 0 := by
    linarith
  exact (mul_eq_zero.mp h').resolve_left hc

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
/-- The subtorus space of `f : A → A₀` lies in the realized space. -/
theorem subtorusSpace_le_space {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ A₀) :
    Rr.subtorusSpace f ≤ Rr.space :=
  Submodule.span_le.mpr (by rintro _ ⟨ν, rfl⟩; exact Rr.vector_mem_space _)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every linear form on the realized space is the inner product with a vector of it. -/
theorem exists_inner_eq (ℓ : Rr.space →ₗ[ℝ] ℝ) :
    ∃ z ∈ Rr.space, ∀ s (hs : s ∈ Rr.space), ⟪z, s⟫ = ℓ ⟨s, hs⟩ := by
  let ℓc : StrongDual ℝ Rr.space := LinearMap.toContinuousLinearMap ℓ
  refine ⟨((InnerProductSpace.toDual ℝ Rr.space).symm ℓc : E), Submodule.coe_mem _,
    fun s hs => ?_⟩
  have h := InnerProductSpace.toDual_symm_apply (x := (⟨s, hs⟩ : Rr.space)) (y := ℓc)
  rw [Submodule.coe_inner] at h
  exact h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The central space of `R` lies in the realized space: it is orthogonal to the auxiliary roots,
which span the orthogonal complement of the realized space. -/
theorem centralSpace_le_space : centralSpace R ≤ Rr.space := by
  intro y hy
  rw [mem_centralSpace_iff] at hy
  have hle : Submodule.span ℝ (Rr.pad : Set E) ≤ (ℝ ∙ y)ᗮ := by
    rw [Submodule.span_le]
    intro α hα
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hy α ((Rr.roots α).mpr (Or.inl hα))
  have hy' : y ∈ (Submodule.span ℝ (Rr.pad : Set E))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have := hle hu
    rwa [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm] at this
  rwa [Rr.padSpan, Submodule.orthogonal_orthogonal] at hy'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Every relative root of `i` is realized by a root of `R` in the realized space. -/
theorem exists_root_of_mem_relativeRoots {χ : characterLattice A₀} (hχ : χ ∈ relativeRoots i) :
    ∃ α ∈ R, ∀ v : RealTorusSpace.V A₀,
      ⟪α, (Rr.equiv v : E)⟫ = RealTorusSpace.eval A₀ χ v := by
  obtain ⟨z, hz, hzℓ⟩ :=
    Rr.exists_inner_eq ((RealTorusSpace.eval A₀ χ).comp Rr.equiv.symm.toLinearMap)
  have h : ∀ v : RealTorusSpace.V A₀, ⟪z, (Rr.equiv v : E)⟫ = RealTorusSpace.eval A₀ χ v := by
    intro v
    rw [hzℓ _ (Rr.equiv v).2]
    simp
  refine ⟨z, (Rr.roots z).mpr (Or.inr ⟨hz, χ, hχ, fun ν => ?_⟩), h⟩
  rw [h]
  simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Under `RealizesReflections`, the linear form of a rational character of `G` is the inner
product with a vector of the central space of `R`. -/
theorem exists_central_charFunctional (hR : Rr.RealizesReflections) (ψ : rationalCharacters G) :
    ∃ z ∈ centralSpace R, ∀ s (hs : s ∈ Rr.space), Rr.charFunctional ψ ⟨s, hs⟩ = ⟪z, s⟫ := by
  obtain ⟨z, hz, hzℓ⟩ := Rr.exists_inner_eq (Rr.charFunctional ψ)
  refine ⟨z, ?_, fun s hs => (hzℓ s hs).symm⟩
  rw [mem_centralSpace_iff]
  intro α hα
  rcases (Rr.roots α).mp hα with hp | ⟨hs, -⟩
  · have hα' : α ∈ Rr.spaceᗮ := Rr.padSpan ▸ Submodule.subset_span hp
    exact (Submodule.mem_orthogonal' _ _).mp hα' z hz
  · rw [real_inner_comm, hzℓ α hs]
    exact Rr.charFunctional_root hR ψ hα hs

end RootRealization

namespace LeviTorus

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
  {Rr : RootRealization i R} {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G}
  {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
/-- **Central separation, integral form.** A cocharacter `ν` of the torus `A` of a Levi torus
`V`, on whose image in `A₀` every relative root and the restriction of every rational character
of the connected reductive group `G` vanish, is trivial. -/
theorem cocharacter_eq_zero (V : LeviTorus Rr m δ θ) (hG : IsConnectedReductive G)
    (ν : cocharacterLattice V.torus)
    (hroot : ∀ χ ∈ relativeRoots i, latticePairing A₀ χ (ν ≫ V.f) = 0)
    (hψ : ∀ ψ : rationalCharacters G,
      latticePairing A₀ (torusCharacterRestrict i ψ) (ν ≫ V.f) = 0) :
    ν = 0 := by
  have := hG.smooth
  have := hG.connectedSpace
  have hcent := rootAnnihilatorCentrality F G A₀ Rr.split i (ν ≫ V.f) hroot
  obtain ⟨Z, a, ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨g, hg⟩ := ha.exists_factor isSplitTorus_gm hcent
  have hfin := ha.finiteIndex_range_characterRestrict hG
  let gc : cocharacterLattice Z := Additive.ofMul g
  have hpair : ∀ ψ : rationalCharacters G,
      latticePairing Z (torusCharacterRestrict a ψ) gc = 0 := by
    intro ψ
    rw [← hψ ψ, latticePairing_apply, latticePairing_apply]
    congr 1
    change Additive.ofMul (g ≫ a ≫ ψ.toMul) =
      Additive.ofMul (CommGroupScheme.groupHom (ν ≫ V.f) ≫ i ≫ ψ.toMul)
    rw [← Category.assoc, hg, Category.assoc]
  have hgc : gc = 0 := by
    apply ha.1.1.1.isPerfPair_latticePairing.bijective_right.injective
    refine LinearMap.ext fun φ => ?_
    rw [LinearMap.flip_apply, LinearMap.flip_apply, map_zero]
    obtain ⟨ψ, hψφ⟩ := AddSubgroup.nsmul_index_mem (characterRestrict a).range
      ((rationalCharacters.equivCharacterLattice Z).symm φ)
    have h := hpair ψ
    have hr : torusCharacterRestrict a ψ =
        (characterRestrict a).range.index • φ := by
      change rationalCharacters.equivCharacterLattice Z (characterRestrict a ψ) = _
      rw [hψφ, map_nsmul, AddEquiv.apply_symm_apply]
    rw [hr, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hfin.index_ne_zero)
  have hg0 : g = CommGroupScheme.groupHom (0 : cocharacterLattice Z) := by
    change CommGroupScheme.groupHom gc = _
    rw [hgc]
  have hzero : ∀ {U : Over (Spec (CommRingCat.of F))}
      (x : U ⟶ (Gm (Spec (CommRingCat.of F))).X),
      (x ≫ (CommGroupScheme.groupHom ν).hom.hom) ≫ V.fM.hom.hom = 1 := by
    intro U x
    have : Mono m.hom.hom := V.centralizer.1
    apply (cancel_mono m.hom.hom).mp
    have h1 : CommGroupScheme.groupHom ν ≫ V.fM ≫ m = g ≫ a := by
      rw [V.inLevi, hg]
      rfl
    have h2 := congrArg (fun q => x ≫ q.hom.hom) h1
    simp only [Grp.comp_hom_hom, hg0, ← Category.assoc, comp_groupHom_zero,
      MonObj.one_comp] at h2
    rw [h2, MonObj.one_comp]
  apply V.split.isPerfPair_latticePairing.bijective_right.injective
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.flip_apply, LinearMap.flip_apply, map_zero]
  obtain ⟨n, hn, χ, hχ⟩ := V.finiteIndex φ
  have h : latticePairing V.torus (restrictCharacter V.fM χ.val) ν = 0 := by
    rw [latticePairing_apply]
    have : ν ≫ restrictCharacter V.fM χ.val = 0 := by
      apply CommGroupScheme.hom_ext_points
      intro U x
      rw [comp_groupHom_zero]
      change x ≫ (CommGroupScheme.groupHom ν ≫ V.fM ≫ χ.val.toMul).hom.hom = 1
      rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hzero x,
        MonObj.one_comp]
    rw [this, map_zero]
  rw [hχ, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
/-- **Central separation.** A real cocharacter `w` of the torus `A` of a Levi torus `V`, at
which the restrictions to `A` of every relative root and of every rational character of the
connected reductive group `G` vanish, is zero. -/
theorem eq_zero_of_eval (V : LeviTorus Rr m δ θ) (hG : IsConnectedReductive G)
    (w : RealTorusSpace.V V.torus)
    (hroot : ∀ χ ∈ relativeRoots i, RealTorusSpace.eval V.torus (V.f ≫ χ) w = 0)
    (hψ : ∀ ψ : rationalCharacters G,
      RealTorusSpace.eval V.torus (V.f ≫ torusCharacterRestrict i ψ) w = 0) :
    w = 0 := by
  classical
  let J : Set (characterLattice V.torus) :=
    {φ | (∃ χ ∈ relativeRoots i, φ = V.f ≫ χ) ∨ ∃ ψ, φ = V.f ≫ torusCharacterRestrict i ψ}
  obtain ⟨I, _, ⟨e⟩⟩ := V.split
  let eC : V.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of F)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let ex : characterLattice V.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv F I)).toIntLinearEquiv
  have : Module.Finite ℤ (characterLattice V.torus) := Module.Finite.equiv ex.symm
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Submodule.span ℤ J)
  have hJ : ((s : Set (characterLattice V.torus))) ⊆ Submodule.span ℤ J :=
    hs ▸ Submodule.subset_span
  have hw : w ∈ RealTorusSpace.rootAnnihilator V.torus (s : Set _) := by
    rw [RealTorusSpace.mem_rootAnnihilator]
    intro α hα
    have hαJ := hJ hα
    clear hα
    induction hαJ using Submodule.span_induction with
    | mem φ hφ =>
      rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨ψ, rfl⟩
      exacts [hroot χ hχ, hψ ψ]
    | zero => simp [RealTorusSpace.eval_eq_pair]
    | add x y _ _ hx hy =>
      simp only [RealTorusSpace.eval_eq_pair, TensorProduct.tmul_add, map_add,
        LinearMap.add_apply] at hx hy ⊢
      rw [hx, hy, add_zero]
    | smul n x _ hx =>
      simp only [RealTorusSpace.eval_eq_pair, TensorProduct.tmul_smul, map_zsmul,
        LinearMap.smul_apply] at hx ⊢
      rw [hx, smul_zero]
  have hle : RealTorusSpace.rootAnnihilator V.torus (s : Set _) ≤ ⊥ := by
    rw [RealTorusSpace.rootAnnihilator_le_iff_integral]
    intro ν hν
    have hspan : Submodule.span ℤ J ≤ LinearMap.ker ((latticePairing V.torus).flip ν) := by
      rw [← hs, Submodule.span_le]
      intro α hα
      exact hν α hα
    have hJν : ∀ α ∈ J, latticePairing V.torus α ν = 0 := fun α hα =>
      hspan (Submodule.subset_span hα)
    have hν0 : ν = 0 := by
      refine V.cocharacter_eq_zero hG ν (fun χ hχ => ?_) (fun ψ => ?_)
      · have := hJν _ (Or.inl ⟨χ, hχ, rfl⟩)
        rwa [latticePairing_apply, ← Category.assoc] at this
      · have := hJν _ (Or.inr ⟨ψ, rfl⟩)
        rwa [latticePairing_apply, ← Category.assoc] at this
    rw [hν0, TensorProduct.tmul_zero]
    exact Submodule.zero_mem _
  exact (Submodule.mem_bot ℝ).mp (hle hw)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional ℝ E] in
/-- The restriction to `A` along `fM` of the restriction to `M` of a rational character `ψ` of
`G` is the restriction of `ψ` along `A → A₀ → G`. -/
theorem restrictCharacter_characterRestrict (V : LeviTorus Rr m δ θ) (ψ : rationalCharacters G) :
    restrictCharacter V.fM (characterRestrict m ψ) = V.f ≫ torusCharacterRestrict i ψ := by
  change Additive.ofMul (V.fM ≫ m ≫ ψ.toMul) =
    Additive.ofMul (CommGroupScheme.groupHom V.f ≫ i ≫ ψ.toMul)
  rw [← Category.assoc, V.inLevi, Category.assoc]

end LeviTorus

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The pairing of a character `χ` of `T` with the image of a cocharacter of `A` under
`f : A → T` is the pairing of the restriction `f ≫ χ` with that cocharacter. -/
theorem latticePairing_comp {A T : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T)
    (χ : characterLattice T) (ν : cocharacterLattice A) :
    latticePairing T χ (ν ≫ f) = latticePairing A (f ≫ χ) ν := by
  rw [latticePairing_apply, latticePairing_apply, Category.assoc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Real form of `latticePairing_comp`: evaluating `χ` at the image of a real cocharacter under
`f : A → T` is evaluating `f ≫ χ` at it. -/
theorem eval_cocharacterMapReal {A T : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ T)
    (χ : characterLattice T) (w : RealTorusSpace.V A) :
    RealTorusSpace.eval T χ (RealTorusSpace.cocharacterMapReal f w) =
      RealTorusSpace.eval A (f ≫ χ) w := by
  have h : (RealTorusSpace.eval T χ).comp (RealTorusSpace.cocharacterMapReal f) =
      RealTorusSpace.eval A (f ≫ χ) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro r ν
    rw [LinearMap.comp_apply, RealTorusSpace.cocharacterMapReal_tmul, RealTorusSpace.eval_tmul,
      RealTorusSpace.eval_tmul, latticePairing_comp]
  exact LinearMap.congr_fun h w

/-- An endomorphism `T` of an abelian group whose kernel is not enlarged by `T²` has the kernel
of `T` as the kernel of each positive power: `T^k x = 0` implies `T x = 0`. -/
theorem apply_eq_zero_of_pow_apply_eq_zero {L : Type*} [AddCommGroup L] (T : L →ₗ[ℤ] L)
    (hT : ∀ x, T (T x) = 0 → T x = 0) : ∀ (k : ℕ) (x : L), (T ^ k) x = 0 → T x = 0
  | 0, x, h => by
    rw [pow_zero, Module.End.one_apply] at h
    rw [h, map_zero]
  | k + 1, x, h => by
    rw [pow_succ, Module.End.mul_apply] at h
    exact hT x (apply_eq_zero_of_pow_apply_eq_zero T hT k (T x) h)

/-- **Cayley–Hamilton with the factor at `0` split off.** For an endomorphism `T` of a finitely
generated free abelian group, the characteristic polynomial is `X^k g` with `g(0) ≠ 0`, so that
`T^k g(T) = 0`. -/
theorem exists_pow_aeval_eq_zero {L : Type*} [AddCommGroup L] [Module.Free ℤ L]
    [Module.Finite ℤ L] (T : L →ₗ[ℤ] L) :
    ∃ g : Polynomial ℤ, ∃ k : ℕ, g.coeff 0 ≠ 0 ∧ ∀ x, (T ^ k) (Polynomial.aeval T g x) = 0 := by
  obtain ⟨g, hpg, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    T.charpoly T.charpoly_monic.ne_zero 0
  rw [map_zero, sub_zero] at hpg hndvd
  refine ⟨g, T.charpoly.rootMultiplicity 0, fun h0 => hndvd (Polynomial.X_dvd_iff.mpr h0),
    fun x => ?_⟩
  have h := LinearMap.aeval_self_charpoly T
  rw [hpg, map_mul, map_pow, Polynomial.aeval_X] at h
  exact LinearMap.congr_fun h x

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The endomorphism `χ ↦ χ ∘ δ - χ` of the rational characters of a group scheme `H`, for an
endomorphism `δ` of `H`. Its kernel consists of the `δ`-invariant characters. -/
def characterTwistDifference {H : GroupScheme (Spec (CommRingCat.of F))} (δ : H ⟶ H) :
    rationalCharacters H →ₗ[ℤ] rationalCharacters H :=
  (characterRestrict δ - AddMonoidHom.id (rationalCharacters H)).toIntLinearMap

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem characterTwistDifference_apply {H : GroupScheme (Spec (CommRingCat.of F))} (δ : H ⟶ H)
    (χ : rationalCharacters H) :
    characterTwistDifference δ χ = characterRestrict δ χ - χ := rfl

section Height

variable [IsAffineHom G.X.hom]

/-- **Central components of heights vanish.** Let `V` be a Levi torus for a Levi `m : M → G` of a
connected reductive group, and `D` height data on its subtorus space `a` such that the pairing of
`D` is realized by restriction to `A`, the subgroups `N(P)` lie in the kernels of the rational
characters of `G`, and every restriction of a rational character of `G` to `A` has a nonzero
multiple which is the restriction of a rational character of `G` whose restriction to `M` is
`θ`-fixed. Then every height `H_S(n)` of a point `n ∈ N(S')` is orthogonal to the vectors of `a`
orthogonal to all roots. -/
theorem TwistedHeightData.inner_height_eq_zero {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : A₀.toGrp ⟶ G} {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ⟶ G}
    {θ : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ θ)
    (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hG : IsConnectedReductive G) (hR : Rr.RealizesReflections)
    (hLevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (hembed : D.embedM = rationalPoints.map m)
    (hpair : Rr.RealizesPairing V.f V.fM D.pair)
    (hfix : ∀ ψ : rationalCharacters G, ∃ ψ' : rationalCharacters G, ∃ c : ℤ, c ≠ 0 ∧
      (∀ x, rationalCharacterEval ψ' (rationalPoints.map m (D.θ x)) =
        rationalCharacterEval ψ' (rationalPoints.map m x)) ∧
      V.f ≫ torusCharacterRestrict i ψ' = c • (V.f ≫ torusCharacterRestrict i ψ))
    (hN : ∀ P ∈ parabolics R (Rr.subtorusSpace V.f), ∀ u ∈ D.N P,
      ∀ ψ : rationalCharacters G, rationalCharacterEval ψ u = 1)
    {S S' : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (hS' : S' ∈ parabolics R (Rr.subtorusSpace V.f)) {n : rationalPoints G} (hn : n ∈ D.N S') :
    ∀ z ∈ Rr.subtorusSpace V.f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, (D.height n S : E)⟫ = 0 := by
  intro z _ hzR
  have hHa : (D.height n S : E) ∈ Rr.subtorusSpace V.f := (D.height n S).2
  -- Step 1: every character form vanishes at the height.
  have h1 : ∀ ψ : rationalCharacters G,
      Rr.charFunctional ψ ⟨(D.height n S : E), Rr.subtorusSpace_le_space V.f hHa⟩ = 0 := by
    intro ψ
    obtain ⟨ψ', c, hc, hψ'fix, hψ'c⟩ := hfix ψ
    let χ : fixedCharacters M D.θ := ⟨characterRestrict m ψ', fun x => by
      rw [rationalCharacterEval_characterRestrict, rationalCharacterEval_characterRestrict]
      exact hψ'fix x⟩
    have h0 : D.pair χ (D.height n S) = 0 :=
      D.pair_height_eq_zero ψ' χ
        (fun x => by rw [hembed]; exact rationalCharacterEval_characterRestrict m ψ' x)
        hS (fun u hu => hN S hS u hu ψ') (hN S' hS' n hn ψ')
    have key : ∀ x (hx : x ∈ Submodule.span ℝ
        (Set.range fun ν : cocharacterLattice V.torus => Rr.vector (ν ≫ V.f))),
        D.pair χ ⟨x, hx⟩ =
          (c : ℝ) * Rr.charFunctional ψ ⟨x, Rr.subtorusSpace_le_space V.f hx⟩ := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx' =>
        obtain ⟨ν, rfl⟩ := hx'
        rw [hpair χ ν, Rr.charFunctional_vector, V.restrictCharacter_characterRestrict, hψ'c,
          latticePairing_comp, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul]
        push_cast
        ring
      | zero =>
        change D.pair χ 0 = (c : ℝ) * Rr.charFunctional ψ 0
        simp
      | add x y hx hy ihx ihy =>
        change D.pair χ (⟨x, hx⟩ + ⟨y, hy⟩) = (c : ℝ) * Rr.charFunctional ψ
          (⟨x, Rr.subtorusSpace_le_space V.f hx⟩ + ⟨y, Rr.subtorusSpace_le_space V.f hy⟩)
        rw [map_add, map_add, ihx, ihy, mul_add]
      | smul r x hx ih =>
        change D.pair χ (r • ⟨x, hx⟩) = (c : ℝ) * Rr.charFunctional ψ
          (r • ⟨x, Rr.subtorusSpace_le_space V.f hx⟩)
        rw [map_smul, map_smul, ih, smul_eq_mul, smul_eq_mul, mul_left_comm]
    have h := key _ hHa
    rw [show (⟨(D.height n S : E), hHa⟩ : Rr.subtorusSpace V.f) = D.height n S from rfl, h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hc)
  -- Step 2: the projection `y` of the height on the central space is killed by every character
  -- form.
  set C := centralSpace R with hC
  set y : E := C.starProjection (D.height n S : E) with hy
  have hyC : y ∈ C := C.starProjection_apply_mem _
  have hHy : (D.height n S : E) - y ∈ Cᗮ := C.sub_starProjection_mem_orthogonal _
  have hyS : y ∈ Rr.space := Rr.centralSpace_le_space hyC
  have h2 : ∀ ψ : rationalCharacters G, Rr.charFunctional ψ ⟨y, hyS⟩ = 0 := by
    intro ψ
    obtain ⟨zψ, hzψ, hzψℓ⟩ := Rr.exists_central_charFunctional hR ψ
    have e1 := hzψℓ _ (Rr.subtorusSpace_le_space V.f hHa)
    rw [h1 ψ] at e1
    have e2 : ⟪zψ, (D.height n S : E) - y⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hzψ hHy
    rw [inner_sub_right, ← e1, zero_sub, neg_eq_zero] at e2
    rw [hzψℓ, e2]
  -- Step 3: `y` lies in the subtorus space, hence comes from a real cocharacter of `A`.
  obtain ⟨h₀, ha⟩ := hLevi
  have hya : y ∈ Rr.subtorusSpace V.f := by
    rw [ha]
    exact centralSpace_le_leviSpaceOf h₀ hyC
  let φ : RealTorusSpace.V V.torus →ₗ[ℝ] E :=
    Rr.space.subtype ∘ₗ Rr.equiv.toLinearMap ∘ₗ RealTorusSpace.cocharacterMapReal V.f
  have hrange : Rr.subtorusSpace V.f ≤ LinearMap.range φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ν, rfl⟩
    exact ⟨(1 : ℝ) ⊗ₜ[ℤ] ν, rfl⟩
  obtain ⟨w, hw⟩ := hrange hya
  have hwy : Rr.equiv (RealTorusSpace.cocharacterMapReal V.f w) = ⟨y, hyS⟩ := Subtype.ext hw
  have hw0 : w = 0 := by
    refine V.eq_zero_of_eval hG w (fun χ hχ => ?_) (fun ψ => ?_)
    · obtain ⟨α, hα, hαχ⟩ := Rr.exists_root_of_mem_relativeRoots hχ
      rw [← eval_cocharacterMapReal, ← hαχ, hwy]
      exact (mem_centralSpace_iff (R := R)).mp hyC α hα
    · rw [← eval_cocharacterMapReal, ← h2 ψ, ← hwy]
      simp [RootRealization.charFunctional]
  have hy0 : y = 0 := by
    rw [← hw, hw0, map_zero]
  rw [hy0, sub_zero] at hHy
  have hzC : z ∈ C := by
    rw [hC, mem_centralSpace_iff]
    exact hzR
  exact Submodule.inner_right_of_mem_orthogonal hzC hHy

omit [IsAffine M.X.left] [IsAffineHom G.X.hom] in
/-- The ambient group of height data is connected reductive: it is the generic fibre of the
reductive integral model. -/
theorem TwistedHeightData.isConnectedReductive (D : TwistedHeightData B U M R a) :
    IsConnectedReductive G :=
  (D.redG.isConnectedReductive_algebraMap F).of_iso D.ambient.genericIso.symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine G.X.left]
  [IsAffine M.X.left] [FiniteDimensional ℝ E] in
/-- **`θ`-fixed multiples.** Let `V` be a Levi torus of a Levi `m : M → G` of a connected
reductive group, with automorphism data `m ≫ δ = δM ≫ m` and `θ = δM` on rational points. For
every rational character `ψ` of `G` there are a rational character `ψ'` of `G` and an integer
`c ≠ 0` such that the restriction of `ψ'` to `M` is `θ`-fixed and `ψ'` restricts on `A` to `c`
times the restriction of `ψ`.

With `T = δ^* - 1` on `X^*(G)`, write the characteristic polynomial of `T` as `X^k g` with
`g(0) ≠ 0` and take `ψ' = g(T) ψ`. Then `T^k ψ' = 0`, so the restriction `χ` of `ψ'` to `M`
satisfies `T_M^k χ = 0` for `T_M = δM^* - 1`. The kernel of `T_M²` is that of `T_M`: if
`T_M² χ = 0`, the character `T_M χ` is `θ`-fixed with trivial restriction to `A` (as `A` is
`δ`-fixed and `m` is a monomorphism), so it vanishes by the injectivity of restriction on
`θ`-fixed characters. Hence `χ` is `θ`-fixed. On `A` the operator `T` restricts to zero, so `ψ'`
restricts to `g(0)` times the restriction of `ψ`. -/
theorem LeviTorus.exists_fixed_multiple {A₀ : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : A₀.toGrp ⟶ G} {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ⟶ G}
    {θ : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ θ)
    (hG : IsConnectedReductive G) {δM : M ⟶ M} (hδ : m ≫ δ = δM ≫ m)
    (hθ : ∀ x, θ x = rationalPoints.map δM x) (ψ : rationalCharacters G) :
    ∃ ψ' : rationalCharacters G, ∃ c : ℤ, c ≠ 0 ∧
      (∀ x, rationalCharacterEval ψ' (rationalPoints.map m (θ x)) =
        rationalCharacterEval ψ' (rationalPoints.map m x)) ∧
      V.f ≫ torusCharacterRestrict i ψ' = c • (V.f ≫ torusCharacterRestrict i ψ) := by
  have := hG.smooth
  have := hG.connectedSpace
  obtain ⟨_, _⟩ := rationalCharacters_free_finite_of_smooth G
  obtain ⟨g, k, hg0, hgk⟩ := exists_pow_aeval_eq_zero (characterTwistDifference δ)
  -- `m` intertwines the two difference operators.
  have hint : ∀ φ : rationalCharacters G,
      characterRestrict m (characterTwistDifference δ φ) =
        characterTwistDifference δM (characterRestrict m φ) := by
    intro φ
    rw [characterTwistDifference_apply, characterTwistDifference_apply, map_sub,
      ← AddMonoidHom.comp_apply (characterRestrict m), ← characterRestrict_comp, hδ,
      characterRestrict_comp, AddMonoidHom.comp_apply]
  have hintk : ∀ (j : ℕ) (φ : rationalCharacters G),
      characterRestrict m ((characterTwistDifference δ ^ j) φ) =
        (characterTwistDifference δM ^ j) (characterRestrict m φ) := by
    intro j
    induction j with
    | zero => intro φ; simp only [pow_zero, Module.End.one_apply]
    | succ j ih =>
      intro φ
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hint]
  -- The torus `A` maps into the `δM`-fixed part of `M`.
  have hfM : V.fM ≫ δM = V.fM := by
    have : Mono m.hom.hom := V.centralizer.1
    have h : (V.fM ≫ δM) ≫ m = V.fM ≫ m := by
      rw [Category.assoc, ← hδ, ← Category.assoc, V.inLevi, Category.assoc, V.fixed]
    exact Grp.hom_ext _ _ ((cancel_mono m.hom.hom).mp (congrArg (fun x => x.hom.hom) h))
  -- The kernel of `T_M²` is the kernel of `T_M`.
  have hkey : ∀ χ : rationalCharacters M,
      characterTwistDifference δM (characterTwistDifference δM χ) = 0 →
        characterTwistDifference δM χ = 0 := by
    intro χ h
    rw [characterTwistDifference_apply δM (characterTwistDifference δM χ), sub_eq_zero] at h
    have hfix1 : ∀ x, rationalCharacterEval (characterTwistDifference δM χ) (θ x) =
        rationalCharacterEval (characterTwistDifference δM χ) x := by
      intro x
      rw [hθ, ← rationalCharacterEval_characterRestrict, h]
    have hfix0 : ∀ x, rationalCharacterEval (0 : rationalCharacters M) (θ x) =
        rationalCharacterEval (0 : rationalCharacters M) x := by
      intro x
      rw [rationalCharacterEval_zero, rationalCharacterEval_zero]
    have hr : restrictCharacter V.fM (characterTwistDifference δM χ) =
        restrictCharacter V.fM 0 := by
      change torusCharacterRestrict V.fM (characterTwistDifference δM χ) =
        torusCharacterRestrict V.fM 0
      rw [map_zero, characterTwistDifference_apply, map_sub, sub_eq_zero]
      change Additive.ofMul (V.fM ≫ δM ≫ χ.toMul) = Additive.ofMul (V.fM ≫ χ.toMul)
      rw [← Category.assoc, hfM]
    exact congrArg Subtype.val (V.injective ⟨_, hfix1⟩ ⟨0, hfix0⟩ hr)
  refine ⟨Polynomial.aeval (characterTwistDifference δ) g ψ, g.coeff 0, hg0, fun x => ?_, ?_⟩
  · have h1 : (characterTwistDifference δM ^ k)
        (characterRestrict m (Polynomial.aeval (characterTwistDifference δ) g ψ)) = 0 := by
      rw [← hintk, hgk, map_zero]
    have h2 := apply_eq_zero_of_pow_apply_eq_zero _ hkey k _ h1
    rw [characterTwistDifference_apply, sub_eq_zero] at h2
    rw [← rationalCharacterEval_characterRestrict, ← rationalCharacterEval_characterRestrict, hθ,
      ← rationalCharacterEval_characterRestrict, h2]
  · -- On `A` the difference operator restricts to zero.
    have hres : ∀ φ : rationalCharacters G,
        V.f ≫ torusCharacterRestrict i (characterTwistDifference δ φ) = 0 := by
      intro φ
      rw [characterTwistDifference_apply, map_sub, Preadditive.comp_sub, sub_eq_zero]
      change Additive.ofMul (CommGroupScheme.groupHom V.f ≫ i ≫ δ ≫ φ.toMul) =
        Additive.ofMul (CommGroupScheme.groupHom V.f ≫ i ≫ φ.toMul)
      rw [show CommGroupScheme.groupHom V.f ≫ i ≫ δ ≫ φ.toMul =
        (CommGroupScheme.groupHom V.f ≫ i ≫ δ) ≫ φ.toMul by simp only [Category.assoc],
        V.fixed, Category.assoc]
    have hsplit : Polynomial.aeval (characterTwistDifference δ) g ψ =
        characterTwistDifference δ (Polynomial.aeval (characterTwistDifference δ) g.divX ψ) +
          g.coeff 0 • ψ := by
      conv_lhs => rw [← Polynomial.X_mul_divX_add g]
      rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.add_apply,
        Module.End.mul_apply, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
        Module.End.one_apply]
    rw [hsplit, map_add, map_zsmul, Preadditive.comp_add, hres, zero_add,
      Preadditive.comp_zsmul]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffine G.X.left] in
/-- Under `RealizesUnipotent`, every rational character of `G` is trivial on the subgroups
`N(P)` of the chambers `P` of the subtorus space: `N(P)` is the group of rational points of a
dynamic unipotent subgroup. -/
theorem RootRealization.rationalCharacterEval_eq_one_of_realizesUnipotent
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    (Rr : RootRealization i R) {A : CommGroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ A₀)
    {N : Finset E → Subgroup (rationalPoints G)} (hU : Rr.RealizesUnipotent f N)
    {P : Finset E} (hP : P ∈ parabolics R (Rr.subtorusSpace f)) {u : rationalPoints G}
    (hu : u ∈ N P) (ψ : rationalCharacters G) : rationalCharacterEval ψ u = 1 := by
  obtain ⟨ν, hreg, rfl⟩ := Rr.exists_regular_cocharacter f hP
  rw [hU ν hreg] at hu
  exact rationalCharacterEval_eq_one_of_mem_unipotent ψ _ hu

/-- **Central components of heights vanish, twisted side.** For height data `D` on the subtorus
space of a Levi torus `V` of `m : M → G`, with `D.embedM = m`, `D.θ` the automorphism `θ` of `V`
induced by `δM` with `m ≫ δ = δM ≫ m`, and the pairing and unipotent subgroups of `D` realized
by `V`, every height `H_S(n)` of a point `n ∈ N(S')` is orthogonal to the vectors of the
subtorus space orthogonal to all roots. -/
theorem TwistedHeightData.inner_height_eq_zero_of_twist
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ⟶ G}
    {θ : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ θ)
    (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hR : Rr.RealizesReflections) (hLevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (hembed : D.embedM = rationalPoints.map m) (hθD : D.θ = θ)
    (hpair : Rr.RealizesPairing V.f V.fM D.pair) (hU : Rr.RealizesUnipotent V.f D.N)
    {δM : M ⟶ M} (hδ : m ≫ δ = δM ≫ m) (hθ : ∀ x, θ x = rationalPoints.map δM x)
    {S S' : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (hS' : S' ∈ parabolics R (Rr.subtorusSpace V.f)) {n : rationalPoints G}
    (hn : n ∈ D.N S') :
    ∀ z ∈ Rr.subtorusSpace V.f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, (D.height n S : E)⟫ = 0 :=
  TwistedHeightData.inner_height_eq_zero V D D.isConnectedReductive hR hLevi hembed hpair
    (fun ψ => by
      rw [hθD]
      exact V.exists_fixed_multiple D.isConnectedReductive hδ hθ ψ)
    (fun _ hP _ hu ψ => Rr.rationalCharacterEval_eq_one_of_realizesUnipotent V.f hU hP hu ψ)
    hS hS' hn

/-- **Central components of heights vanish, untwisted side.** As
`TwistedHeightData.inner_height_eq_zero_of_twist`, for height data whose automorphism `D.θ` is
the identity. -/
theorem TwistedHeightData.inner_height_eq_zero_of_refl
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ⟶ G}
    {θ : rationalPoints M ≃* rationalPoints M} (V : LeviTorus Rr m δ θ)
    (D : TwistedHeightData B U M R (Rr.subtorusSpace V.f))
    (hR : Rr.RealizesReflections) (hLevi : IsLeviSpace R (Rr.subtorusSpace V.f))
    (hembed : D.embedM = rationalPoints.map m) (hθD : D.θ = MulEquiv.refl _)
    (hpair : Rr.RealizesPairing V.f V.fM D.pair) (hU : Rr.RealizesUnipotent V.f D.N)
    {S S' : Finset E} (hS : S ∈ parabolics R (Rr.subtorusSpace V.f))
    (hS' : S' ∈ parabolics R (Rr.subtorusSpace V.f)) {n : rationalPoints G}
    (hn : n ∈ D.N S') :
    ∀ z ∈ Rr.subtorusSpace V.f, (∀ β ∈ R, ⟪β, z⟫ = 0) → ⟪z, (D.height n S : E)⟫ = 0 :=
  TwistedHeightData.inner_height_eq_zero V D D.isConnectedReductive hR hLevi hembed hpair
    (fun ψ => ⟨ψ, 1, one_ne_zero, fun x => by rw [hθD]; rfl, (one_smul ℤ _).symm⟩)
    (fun _ hP _ hu ψ => Rr.rationalCharacterEval_eq_one_of_realizesUnipotent V.f hU hP hu ψ)
    hS hS' hn

end Height

section Actual

/-- **Central components of the actual heights vanish** (both sides of the centralizer
descent). For an arrangement `A` and actual height data `CH`, every twisted height
`H_S(n)` with `n ∈ N(S')` on `G` is orthogonal to the vectors of `𝔞_M̃` orthogonal to all roots
of `R'`, and every height on `D` is orthogonal to the vectors of `𝔞_R` orthogonal to all roots
of `R`. -/
theorem CentralizerHeightData.IsActual.inner_height_eq_zero {F : Type u} [Field F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
    {C : CentralizerModel P} {L : CentralizerLevi C} {A : CentralizerArrangement.{u, v, w, w'} L}
    {UD : TwistedUnit (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D)))}
    {CH : CentralizerHeightData B U M A.R' (A.Rr'.subtorusSpace A.V'.f)
      (TwistedSpace.ofAut (MulEquiv.refl (rationalPoints P.D))) UD L.R A.R
      (A.Rr.subtorusSpace A.V.f)}
    (hCH : CH.IsActual L A.Rr' A.V' A.Rr A.V) :
    (∀ S ∈ parabolics A.R' (A.Rr'.subtorusSpace A.V'.f),
      ∀ S' ∈ parabolics A.R' (A.Rr'.subtorusSpace A.V'.f), ∀ n ∈ CH.twisted.N S',
      ∀ z ∈ A.Rr'.subtorusSpace A.V'.f, (∀ β ∈ A.R', ⟪β, z⟫ = 0) →
        ⟪z, (CH.twisted.height n S : A.E)⟫ = 0) ∧
    (∀ S ∈ parabolics A.R (A.Rr.subtorusSpace A.V.f),
      ∀ S' ∈ parabolics A.R (A.Rr.subtorusSpace A.V.f), ∀ n ∈ CH.centralizer.N S',
      ∀ z ∈ A.Rr.subtorusSpace A.V.f, (∀ β ∈ A.R, ⟪β, z⟫ = 0) →
        ⟪z, (CH.centralizer.height n S : A.E)⟫ = 0) := by
  obtain ⟨-, -, hembT, hθT, hpairT, hUT, -, hembC, hθC, hpairC, hUC, -, -⟩ := hCH
  refine ⟨fun S hS S' hS' n hn => ?_, fun S hS S' hS' n hn => ?_⟩
  · exact CH.twisted.inner_height_eq_zero_of_twist A.V' A.reflections' A.leviSpace' hembT hθT
      hpairT hUT T.preserves (fun _ => rfl) hS hS' hn
  · exact CH.centralizer.inner_height_eq_zero_of_refl A.V A.reflections A.leviSpace hembC hθC
      hpairC hUC hS hS' hn

end Actual

end Langlands.Endoscopy.Weighted
