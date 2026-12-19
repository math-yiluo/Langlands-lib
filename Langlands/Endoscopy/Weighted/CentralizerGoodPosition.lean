import Langlands.Endoscopy.Weighted.CentralizerArrangement
import Langlands.GroupScheme.IntegralModel.MaximalCompact
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.Representation.Plancherel.SplitTorusCompactKernel
import Langlands.Geometry.Building.KPZeroNormKernel

/-! # Bounded points of the Levi tori of the centralizer descent lie in the hyperspecial groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Pointwise

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v w w'

attribute [local instance] twistedHeightTopology

/-- A compact subgroup whose elements commute with every element of a maximal compact subgroup
`K` lies in `K`. -/
theorem le_of_isCompact_of_commute {H : Type*} [Group H] [TopologicalSpace H]
    [ContinuousMul H] {K S : Subgroup H}
    (hmax : ∀ L : Subgroup H, IsCompact (L : Set H) → K ≤ L → L = K)
    (hK : IsCompact (K : Set H)) (hS : IsCompact (S : Set H))
    (hc : ∀ s ∈ S, ∀ k ∈ K, Commute s k) : S ≤ K := by
  have hN : S ≤ Subgroup.normalizer (K : Set H) := by
    intro s hs
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rwa [(hc s hs h hh).eq, mul_inv_cancel_right]
    · intro hh
      have e : s * h * s⁻¹ = h := by
        have h1 := (hc s hs _ hh).eq
        have h2 : s * (s * h * s⁻¹) = s * h := by
          rw [h1, inv_mul_cancel_right]
        exact mul_left_cancel h2
      rwa [e] at hh
  have hcoe : ((K ⊔ S : Subgroup H) : Set H) = (K : Set H) * (S : Set H) :=
    Subgroup.coe_mul_of_right_le_normalizer_left K S hN
  have hL : K ⊔ S = K := hmax _ (hcoe ▸ hK.mul hS) le_sup_left
  exact hL ▸ le_sup_right

section IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The generic fibre of a reductive integral model is connected reductive. -/
theorem isConnectedReductive_of_integralModel {M : GroupScheme (Spec (CommRingCat.of F))}
    (𝓜 : LocalFieldIntegralModel F M) (h𝓜 : IsReductive 𝓜.group) : IsConnectedReductive M :=
  IsConnectedReductive.of_iso 𝓜.genericIso.symm (h𝓜.isConnectedReductive_algebraMap F)

/-- A compact subgroup of `M(F)` commuting elementwise with the integral points of a reductive
integral model of `M` lies in those integral points, since they form a maximal compact
subgroup. -/
theorem le_integralPoints_of_isCompact_of_commute {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] (𝓜 : LocalFieldIntegralModel F M) (h𝓜 : IsReductive 𝓜.group)
    (S : Subgroup (rationalPoints M))
    (hS : letI := rationalPointTopology F M.X; IsCompact (S : Set (rationalPoints M)))
    (hc : ∀ s ∈ S, ∀ k ∈ 𝓜.integralPoints, Commute s k) : S ≤ 𝓜.integralPoints := by
  let := rationalPointTopology F M.X
  have hM : IsConnectedReductive M := isConnectedReductive_of_integralModel 𝓜 h𝓜
  obtain ⟨hK, hmax⟩ := IntegralModel.maximalCompactStatement F M hM 𝓜
    (h𝓜.isConnectedReductive_algebraMap 𝓀[F])
  have : LocallyOfFiniteType M.X.hom := by
    have := hM.smooth
    infer_instance
  have : IsTopologicalGroup (rationalPoints M) := rationalPoint_isTopologicalGroup F M
  exact le_of_isCompact_of_commute hmax hK hS hc

end IntegralModel

section LeviTorus

variable {F : Type u} [Field F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {m : M ⟶ G} {δ : G ⟶ G}
  {θ : rationalPoints M ≃* rationalPoints M}

/-- The image in `M(F)` of a rational point of a Levi torus is central in `M(F)`: `M` is the
centralizer of the torus in `G`, embedded by a monomorphism. -/
theorem LeviTorus.commute_map_fM (V : LeviTorus Rr m δ θ) (a : rationalPoints V.torus.toGrp)
    (y : rationalPoints M) : Commute (rationalPoints.map V.fM a) y := by
  have : Mono m.hom.hom := V.centralizer.1
  have hy : rationalPoints.map m y ∈
      (torusCentralizer (CommGroupScheme.groupHom V.f ≫ i)).carrier (Over.mk (𝟙 _)) := by
    rw [← V.centralizer.2]
    exact SubgroupFunctor.mem_range.2 ⟨y, rfl⟩
  have hc := hy (Over.mk (𝟙 _)) (𝟙 _) a
  rw [Category.id_comp] at hc
  have e : a ≫ (CommGroupScheme.groupHom V.f ≫ i).hom.hom =
      rationalPoints.map m (rationalPoints.map V.fM a) := by
    rw [← V.inLevi]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [e] at hc
  have hinj : Function.Injective (rationalPoints.map m) := fun x y h =>
    (cancel_mono m.hom.hom).1 h
  apply hinj
  rw [map_mul, map_mul]
  exact hc.symm.eq

end LeviTorus

section Twisted

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G} {R : Finset E}
  {Rr : RootRealization i R} {δ : G ⟶ G} {θ : rationalPoints M ≃* rationalPoints M}

/-- **Good position on the twisted side.** Every compact subgroup of the rational points of a
Levi torus `A` of `m : M ⟶ G` maps into the hyperspecial subgroup `K = 𝒢(𝒪)` of `G(F)`: its
image in `M(F)` is compact and central, hence inside the maximal compact subgroup `𝓜(𝒪)`, which
lies in `K`. -/
theorem TwistedLeviModel.map_le_integralPoints_of_isCompact (T : TwistedLeviModel B U m)
    (V : LeviTorus Rr m δ θ) [IsAffine V.torus.X.left]
    (S : Subgroup (rationalPoints V.torus.toGrp))
    (hS : letI := rationalPointTopology F V.torus.X
      IsCompact (S : Set (rationalPoints V.torus.toGrp))) :
    S.map (rationalPoints.map (V.fM ≫ m)) ≤ T.ambient.integralPoints := by
  have hM := isConnectedReductive_of_integralModel T.levi T.redM
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have hle : S.map (rationalPoints.map V.fM) ≤ T.levi.integralPoints := by
    apply le_integralPoints_of_isCompact_of_commute T.levi T.redM
    · let := rationalPointTopology F V.torus.X
      let := rationalPointTopology F M.X
      rw [Subgroup.coe_map]
      exact hS.image (continuous_rationalPointMap F V.fM.hom.hom)
    · rintro _ ⟨a, -, rfl⟩ k -
      exact V.commute_map_fM a k
  rintro _ ⟨a, ha, rfl⟩
  have h1 := hle ⟨a, ha, rfl⟩
  rw [← T.levelM, Subgroup.mem_comap] at h1
  rw [← T.level]
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h1

/-- **Good position on the twisted side, bounded points.** A rational point of a Levi torus
`A` all of whose rational characters have absolute value one maps into the hyperspecial
subgroup `K = 𝒢(𝒪)` of `G(F)`. -/
theorem TwistedLeviModel.map_mem_integralPoints_of_mem_commonNormKernel
    (T : TwistedLeviModel B U m) (V : LeviTorus Rr m δ θ) {a : rationalPoints V.torus.toGrp}
    (ha : a ∈ Plancherel.rationalCommonNormKernel V.torus.toGrp) :
    rationalPoints.map (V.fM ≫ m) a ∈ T.ambient.integralPoints := by
  have : IsAffineHom V.torus.toGrp.X.hom := V.split.isAffineHom
  have : IsAffine V.torus.X.left := isAffine_of_isAffineHom V.torus.toGrp.X.hom
  exact T.map_le_integralPoints_of_isCompact V _
    (Plancherel.SplitTorus.isCompact_commonNormKernel V.split) ⟨a, ha, rfl⟩

/-- The bounded-point form of `TwistedLeviModel.map_mem_integralPoints_of_mem_commonNormKernel`
for the valuation of `F`: the points with `v(χ(a)) = 1` for every rational character `χ`. -/
theorem TwistedLeviModel.map_mem_integralPoints_of_mem_characterValuationKernel
    (T : TwistedLeviModel B U m) (V : LeviTorus Rr m δ θ) {a : rationalPoints V.torus.toGrp}
    (ha : a ∈ Geometry.Building.characterValuationKernel (ValuativeRel.valuation F)
      V.torus.toGrp) :
    rationalPoints.map (V.fM ≫ m) a ∈ T.ambient.integralPoints := by
  rw [Geometry.Building.characterValuationKernel_eq_rationalCommonNormKernel] at ha
  exact T.map_mem_integralPoints_of_mem_commonNormKernel V ha

end Twisted

section Centralizer

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {E : Type w'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
  {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j} {C : CentralizerModel P}
  {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i₀ : A₀.toGrp ⟶ P.D} {R : Finset E}
  {Rr : RootRealization i₀ R} {δ : P.D ⟶ P.D}

/-- A Levi torus of a Levi `R ⊇ T*` of `D` lands in the centralizer of `T*` in `D`. -/
theorem CentralizerLevi.range_le_torusCentralizer (L : CentralizerLevi C)
    {θ : rationalPoints L.R ≃* rationalPoints L.R} (V : LeviTorus Rr (L.l ≫ L.p) δ θ) :
    SubgroupFunctor.range (V.fM ≫ L.l ≫ L.p) ≤ torusCentralizer C.t := by
  intro W g hg
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.1 hg
  intro W' b s
  have hs : s ≫ C.t.hom.hom ∈
      (torusCentralizer (CommGroupScheme.groupHom V.f ≫ i₀)).carrier W' := by
    rw [← V.centralizer.2, ← L.torus]
    refine SubgroupFunctor.mem_range.2 ⟨s ≫ L.tR.hom.hom, ?_⟩
    simp only [Grp.comp_hom_hom, Category.assoc]
  have hc := hs W' (𝟙 _) (b ≫ y)
  rw [Category.id_comp, ← V.inLevi] at hc
  simpa only [Grp.comp_hom_hom, Category.assoc] using hc.symm

/-- **Good position on the centralizer side.** Every compact subgroup of the rational points of
a Levi torus `A` of a Levi `R ⊇ T*` of `D` maps into the hyperspecial subgroup `K_D = 𝒟(𝒪)` of
`D(F)`: `A` lands in the centralizer `T*` of the maximal torus `T*`, and the compact image in
`T*(F)` lies in the maximal compact subgroup `𝒯*(𝒪)`, which maps into `K_D`. -/
theorem CentralizerLevi.map_le_integralPoints_of_isCompact (L : CentralizerLevi C)
    {θ : rationalPoints L.R ≃* rationalPoints L.R} (V : LeviTorus Rr (L.l ≫ L.p) δ θ)
    [IsAffine V.torus.X.left] (S : Subgroup (rationalPoints V.torus.toGrp))
    (hS : letI := rationalPointTopology F V.torus.X
      IsCompact (S : Set (rationalPoints V.torus.toGrp))) :
    S.map (rationalPoints.map (V.fM ≫ L.l ≫ L.p)) ≤ C.model.integralPoints := by
  have hD := isConnectedReductive_of_integralModel C.model C.reductive
  have hT := isConnectedReductive_of_integralModel C.torusModel C.torusReductive
  have : IsAffineHom C.torus.toGrp.X.hom := hT.isAffineHom
  have : IsAffine C.torus.toGrp.X.left := isAffine_of_isAffineHom C.torus.toGrp.X.hom
  have : IsClosedImmersion C.t.hom.hom.left := C.maximal.1.2.1
  have : Mono C.t.hom.hom := Over.mono_of_mono_left _
  have hrep : (torusCentralizer C.t).IsRepresentedBy C.t :=
    ⟨inferInstance, (maximalTorusCentralizer F P.D hD C.torus C.t C.maximal.1).symm⟩
  let φ := hrep.liftOfLE (V.fM ≫ L.l ≫ L.p) (L.range_le_torusCentralizer V)
  have hφ : φ ≫ C.t = V.fM ≫ L.l ≫ L.p := hrep.liftOfLE_comp _ _
  have hle : S.map (rationalPoints.map φ) ≤ C.torusModel.integralPoints := by
    apply le_integralPoints_of_isCompact_of_commute C.torusModel C.torusReductive
    · let := rationalPointTopology F V.torus.X
      let := rationalPointTopology F C.torus.toGrp.X
      rw [Subgroup.coe_map]
      exact hS.image (continuous_rationalPointMap F φ.hom.hom)
    · intro s _ k _
      exact Commute.all s k
  rintro _ ⟨a, ha, rfl⟩
  have h1 := C.torusIntegral.map_mem_integralPoints (hle ⟨a, ha, rfl⟩)
  rw [← hφ]
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h1

/-- **Good position on the centralizer side, bounded points.** A rational point of a Levi
torus `A` of `R` all of whose rational characters have absolute value one maps into the
hyperspecial subgroup `K_D = 𝒟(𝒪)` of `D(F)`. -/
theorem CentralizerLevi.map_mem_integralPoints_of_mem_commonNormKernel (L : CentralizerLevi C)
    {θ : rationalPoints L.R ≃* rationalPoints L.R} (V : LeviTorus Rr (L.l ≫ L.p) δ θ)
    {a : rationalPoints V.torus.toGrp}
    (ha : a ∈ Plancherel.rationalCommonNormKernel V.torus.toGrp) :
    rationalPoints.map (V.fM ≫ L.l ≫ L.p) a ∈ C.model.integralPoints := by
  have : IsAffineHom V.torus.toGrp.X.hom := V.split.isAffineHom
  have : IsAffine V.torus.X.left := isAffine_of_isAffineHom V.torus.toGrp.X.hom
  exact L.map_le_integralPoints_of_isCompact V _
    (Plancherel.SplitTorus.isCompact_commonNormKernel V.split) ⟨a, ha, rfl⟩

/-- The bounded-point form of `CentralizerLevi.map_mem_integralPoints_of_mem_commonNormKernel`
for the valuation of `F`. -/
theorem CentralizerLevi.map_mem_integralPoints_of_mem_characterValuationKernel
    (L : CentralizerLevi C) {θ : rationalPoints L.R ≃* rationalPoints L.R}
    (V : LeviTorus Rr (L.l ≫ L.p) δ θ) {a : rationalPoints V.torus.toGrp}
    (ha : a ∈ Geometry.Building.characterValuationKernel (ValuativeRel.valuation F)
      V.torus.toGrp) :
    rationalPoints.map (V.fM ≫ L.l ≫ L.p) a ∈ C.model.integralPoints := by
  rw [Geometry.Building.characterValuationKernel_eq_rationalCommonNormKernel] at ha
  exact L.map_mem_integralPoints_of_mem_commonNormKernel V ha

end Centralizer

end Langlands.Endoscopy.Weighted
