import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs
import Langlands.Endoscopy.MW.TorusLeviProof
import Langlands.Endoscopy.MW.LeviCentralizerProof
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.GroupScheme.Dynamic.CentralizerDeterminantAutomorphism
import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviDynamicIwasawa
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalIwasawaCompactExistenceProof
import Langlands.Stabilization.Local.WeightedPadic.IntermediateSourceProof
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.Endoscopy.SimultaneousTransfer.RadicalChart
import Langlands.TraceFormula.Local.ConstantTerm.Parabolic
import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.TraceFormula.Local.ConstantTerm.ModulusProof

/-! # Elliptic realization at a prescribed rational origin -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace EllipticRealization
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {F : Type} [Field F]
local notation "𝕊" => Spec (CommRingCat.of F)
variable {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}

/-- Take the largest split torus of the full commutative fixed group.
Its centralizer makes every fixed cocharacter central in the Levi. -/
private theorem existsLeviAt (hG : IsConnectedReductive G) (p : SimultaneousTransfer.Regular α) :
    ∃ (A : MW.LeviSpace α) (χ : (Gm 𝕊).toGrp ⟶ G),
      A.origin.z = p.val ∧ (Dynamic.parabolic χ).IsRepresentedBy A.i ∧
      SubgroupFunctor.range A.m = Dynamic.centralizer χ ∧
      χ ≫ (adjointAt α A.origin.z).hom = χ ∧ EllipticAt A.origin.actM 1 := by
  obtain ⟨R⟩ := p.property
  let : IsCommMonObj R.Z.X := R.commutative
  have : IsAffine R.Z.X.left := isAffine_of_isAffineHom R.Z.X.hom
  have := hG.isAffineHom
  have := hG.smooth
  obtain ⟨S, j, hj, huniv⟩ := exists_largestCentralSplitTorus R.Z (finiteType_coordinateAlgebra R.Z)
  let a := j ≫ R.i
  obtain ⟨ν, hν⟩ := hj.1.1.exists_cocharacter_centralizer a
  let χ := CommGroupScheme.groupHom ν ≫ a
  have hχ : χ ≫ (adjointAt α p.val).hom = χ := by
    have hr := (range_le_endomorphismFixedSubgroup_iff _ _).mp R.represents.2.le
    simp only [χ, a, Category.assoc, hr]
  obtain ⟨P, hp, hm⟩ := MW.ParabolicPair.exists_of_cocharacter hG χ
  have hn : p.val ∈ P.leviPoints α (Over.mk (𝟙 _)) := by
    unfold MW.ParabolicPair.leviPoints MW.ParabolicPair.parabolicPoints
    rw [hp.2, hm]
    apply MW.ParabolicPair.normalizes_of_fixed
    intro V b t
    have he := congrArg (fun f : (Gm 𝕊).toGrp ⟶ G => t ≫ f.hom.hom) hχ
    have hb := constantPoint_naturality G p.val b
    rw [constantPoint_self] at hb
    rw [hb]
    change t ≫ (χ ≫ (adjointAt α p.val).hom).hom.hom = _ at he
    simp only [adjointAt, Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc] at he
    rw [comp_innerIso_hom] at he
    exact he
  obtain ⟨o, ho⟩ := (P.origin_iff p.val).mp hn
  refine ⟨⟨P, o⟩, χ, ho, hp, hm, ?_, ?_⟩
  · change χ ≫ (adjointAt α o.z).hom = χ
    rwa [ho]
  change EllipticAt o.actM 1
  intro ψ hψ
  rw [adjointAt, Iso.trans_hom, innerIso_one_hom, Category.comp_id] at hψ
  have hfix : (ψ ≫ P.m) ≫ (adjointAt α p.val).hom = ψ ≫ P.m := by
    rw [← ho, MW.ParabolicPair.m, Category.assoc, Category.assoc, ← o.restrictP,
      ← Category.assoc P.l, ← o.restrictM, Category.assoc, ← Category.assoc ψ, hψ]
  have hle := (range_le_endomorphismFixedSubgroup_iff _ _).mpr hfix
  obtain ⟨f, hf⟩ : ∃ f, f ≫ R.i = ψ ≫ P.m := ⟨_, R.represents.liftOfLE_comp _ hle⟩
  obtain ⟨g, hg⟩ := huniv (Gm 𝕊) f isSplitTorus_gm (fun _ _ _ _ _ => Commute.all _ _)
  apply isCentral_of_range_le_torusCentralizer P.mono_m
  rw [hm, show Dynamic.centralizer χ = torusCentralizer a from hν, ← hf, ← hg, Category.assoc]
  intro U x hx V b t
  simpa only [Grp.comp_hom_hom, Category.assoc, a] using hx V b (t ≫ g.hom.hom)

open Langlands.AlgebraicGeometry.PointTopology _root_.Topology
open CategoryTheory.CartesianMonoidalCategory
open TraceFormula.Local.ConstantTerm

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Coordinates before fixing the two factors of the integration measure. -/
private structure Presentation {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] (α : G ≅ G) (β : M ≅ M) where
  P : GroupScheme (Spec (CommRingCat.of F))
  U : GroupScheme (Spec (CommRingCat.of F))
  [affineU : IsAffineHom U.X.hom]
  [finiteU : LocallyOfFiniteType U.X.hom]
  incl : P ⟶ G
  levi : M ⟶ P
  radical : U ⟶ P
  parabolic : IsParabolicSubgroup incl
  rational : IsRationalLeviSubgroup levi
  unipotent : LeviSubgroup.IsGeometricUnipotentRadical radical
  decomposition : IsIso (subgroupMultiplication levi radical)
  z : rationalPoints G
  twist : β.hom ≫ levi ≫ incl = (levi ≫ incl) ≫ (adjointAt α z).hom
  action : rationalPoints M → (U ≅ U)
  square : ∀ m, (action m).hom ≫ radical ≫ incl =
    (radical ≫ incl) ≫ (adjointAt α (rationalPoints.map (levi ≫ incl) m * z)).hom
  K : Subgroup (rationalPoints G)
  compact : IsCompact (K : Set (rationalPoints G))
  factor : ∀ g : rationalPoints G, ∃ m : rationalPoints M, ∃ u : rationalPoints U,
    ∃ k ∈ K, g = rationalPoints.map (levi ≫ incl) m * rationalPoints.map (radical ≫ incl) u * k

attribute [local instance] Presentation.affineU Presentation.finiteU

namespace Presentation
variable {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {β : M ≅ M} (L : Presentation α β)

private def i := rationalPoints.map (L.levi ≫ L.incl)
private def j (m : rationalPoints M) := L.i m * L.z
/-- The inclusion of the rational points of the unipotent radical. -/
private abbrev rad := rationalPoints.map (L.radical ≫ L.incl)

private theorem rad_closed [IsAffine L.U.X.left] : IsClosedEmbedding L.rad := by
  have : IsClosedImmersion (L.radical ≫ L.incl).hom.hom.left :=
    L.unipotent.1.isClosedSubgroup.comp L.parabolic.isClosedSubgroup
  exact isClosedEmbedding_rationalPointMap F (L.radical ≫ L.incl).hom.hom

/-- Give the radical coordinates in any specified copy of the image subgroup. -/
private def radicalEquiv [IsAffine L.U.X.left] {H : Subgroup (rationalPoints G)} (hH : H = L.rad.range) :
    rationalPoints L.U ≃ₜ* H := by
  let g := L.rad.codRestrict H (fun x => by rw [hH]; exact ⟨x, rfl⟩)
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => L.rad_closed.injective (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    rw [hH] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := L.rad_closed.continuous.subtype_mk _
    continuous_invFun := L.rad_closed.isInducing.continuous_iff.mpr ?_ }
  have h : L.rad ∘ e.symm = Subtype.val := funext fun y => congrArg Subtype.val (e.apply_symm_apply y)
  change Continuous (L.rad ∘ e.symm)
  rw [h]
  exact continuous_subtype_val

private theorem ad_rad (y : rationalPoints M) (u : rationalPoints L.U) :
    (rationalTwist α).ad (L.j y) (L.rad u) = L.rad (rationalPoints.map (L.action y).hom u) := by
  rw [rationalTwist_ad_eq]
  simp only [rad, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, L.square]
  rfl

private theorem stable (y : rationalPoints M) (x : rationalPoints G) :
    (rationalTwist α).ad (L.j y) x ∈ L.rad.range ↔ x ∈ L.rad.range := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, rfl⟩ := (rationalPoints.mapEquiv (L.action y)).surjective u
    exact ⟨v, ((rationalTwist α).ad (L.j y)).injective ((L.ad_rad y v).trans hu)⟩
  · rintro ⟨u, rfl⟩
    exact ⟨_, (L.ad_rad y u).symm⟩

private theorem normal (m : rationalPoints M) (u : rationalPoints G) (hu : u ∈ L.rad.range) :
    L.i m * u * (L.i m)⁻¹ ∈ L.rad.range := by
  obtain ⟨v, rfl⟩ := ((rationalTwist α).ad (L.j 1)).surjective u
  have h := (L.stable m v).2 ((L.stable 1 v).1 hu)
  have he : L.j m = (rationalTwist α).left (L.i m) (L.j 1) := by
    change L.i m * L.z = L.i m * (L.i 1 * L.z)
    rw [map_one, one_mul]
  rwa [he, TwistedSpace.ad_left, MulEquiv.trans_apply, MulAut.conj_apply] at h

private theorem right (y m : rationalPoints M) :
    L.j ((rationalTwist β).right y m) = (rationalTwist α).right (L.j y) (L.i m) := by
  have hh : L.i (rationalPoints.map β.hom m) = (rationalTwist α).ad L.z (L.i m) := by
    rw [rationalTwist_ad_eq]
    simp only [i, rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, L.twist]
  change L.i (y * rationalPoints.map β.hom m) * L.z =
    (rationalTwist α).right ((rationalTwist α).left (L.i y) L.z) (L.i m)
  rw [map_mul, hh, mul_assoc, TwistedSpace.commute, TwistedSpace.right_eq_left_ad]
  rfl

private theorem levi_closed [IsAffine L.U.X.left] :
    IsClosedEmbedding (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) := by
  let : IsAffineHom L.P.X.hom := L.rational.isAffineHom
  let : IsAffine L.P.X.left := isAffine_of_isAffineHom L.P.X.hom
  let : IsIso (subgroupMultiplication L.levi L.radical) := L.decomposition
  let : IsClosedImmersion L.incl.hom.hom.left := L.parabolic.isClosedSubgroup
  let : LocallyOfFiniteType L.P.X.hom := by rw [← Over.w L.incl.hom.hom]; infer_instance
  let e : (rationalPoints M × rationalPoints L.U) ≃ₜ rationalPoints L.P := {
    toFun p := rationalPoints.map L.levi p.1 * rationalPoints.map L.radical p.2
    invFun p := (leviComponent L.levi L.radical p, radicalComponent L.levi L.radical p)
    left_inv p := Prod.ext (leviComponent_product _ _ _ _) (radicalComponent_product _ _ _ _)
    right_inv p := leviComponent_mul_radicalComponent _ _ p
    continuous_toFun := ((continuous_rationalPointMap F L.levi.hom.hom).comp continuous_fst).mul
      ((continuous_rationalPointMap F L.radical.hom.hom).comp continuous_snd)
    continuous_invFun := (continuous_rationalPointMap F
      (inv (subgroupMultiplication L.levi L.radical) ≫ fst M.X L.U.X)).prodMk
      (continuous_rationalPointMap F (inv (subgroupMultiplication L.levi L.radical) ≫ snd M.X L.U.X)) }
  let ρ := L.radicalEquiv (H := L.rad.range) rfl
  let d := (Homeomorph.refl (rationalPoints M)).prodCongr ρ.symm.toHomeomorph
  have h : IsClosedEmbedding (rationalPoints.map L.incl) :=
    isClosedEmbedding_rationalPointMap F L.incl.hom.hom
  have he : (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) =
      rationalPoints.map L.incl ∘ e ∘ d := by
    funext p
    obtain ⟨m,u⟩ := p
    obtain ⟨v,rfl⟩ := ρ.surjective u
    change L.i m * L.rad v = rationalPoints.map L.incl
      (rationalPoints.map L.levi m * rationalPoints.map L.radical (ρ.symm (ρ v)))
    rw [ContinuousMulEquiv.symm_apply_apply, map_mul]
    simp only [i, rad, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [he]
  exact h.comp (e.isClosedEmbedding.comp d.isClosedEmbedding)

private theorem twisted_closed [IsAffine L.U.X.left] :
    IsClosedEmbedding (fun p : rationalPoints M × L.rad.range =>
      (rationalTwist α).right (L.j p.1) p.2.val) := by
  let ρ := L.radicalEquiv (H := L.rad.range) rfl
  let a : rationalPoints L.U ≃ₜ* rationalPoints L.U := {
    toMulEquiv := rationalPoints.mapEquiv (L.action 1)
    continuous_toFun := continuous_rationalPointMap F (L.action 1).hom.hom.hom
    continuous_invFun := continuous_rationalPointMap F (L.action 1).inv.hom.hom }
  let e := ρ.symm.trans (a.trans ρ)
  let d := (Homeomorph.refl (rationalPoints M)).prodCongr e.toHomeomorph
  have he : (fun p : rationalPoints M × L.rad.range => (rationalTwist α).right (L.j p.1) p.2.val) =
      Homeomorph.mulRight L.z ∘ (fun p : rationalPoints M × L.rad.range => L.i p.1 * p.2.val) ∘ d := by
    funext p
    obtain ⟨m,u⟩ := p
    obtain ⟨v,rfl⟩ := ρ.surjective u
    have h := L.ad_rad 1 v
    rw [j, map_one, one_mul] at h
    change (rationalTwist α).right ((rationalTwist α).left (L.i m) L.z) (L.rad v) =
      L.i m * L.rad (a (ρ.symm (ρ v))) * L.z
    rw [ContinuousMulEquiv.symm_apply_apply, TwistedSpace.commute, TwistedSpace.right_eq_left_ad,
      h, mul_assoc]
    rfl
  rw [he]
  exact (Homeomorph.mulRight L.z).isClosedEmbedding.comp (L.levi_closed.comp d.isClosedEmbedding)


/-- The untwisted and twisted product embeddings supply the two chart maps. -/
private def chart : LeviChart (rationalTwist α) (rationalTwist β) := by
  have : IsAffine L.U.X.left := isAffine_of_isAffineHom L.U.X.hom
  let P : LeviChart (rationalTwist α) (rationalTwist β) := {
    i := ⟨L.i, continuous_rationalPointMap F (L.levi ≫ L.incl).hom.hom⟩
    U := L.rad.range
    K := L.K
    closed := L.rad_closed.isClosed_range
    compact := L.compact
    normal := L.normal
    levi := L.levi_closed
    factor := by
      intro g
      obtain ⟨m,u,k,hk,hg⟩ := L.factor g
      exact ⟨m, _, ⟨u, rfl⟩, k, hk, hg⟩
    ambient := rationalTwist_isTopological α
    leviTopological := rationalTwist_isTopological β
    j := L.j
    left := by
      intro m y
      change L.i (m*y) * L.z = L.i m * (L.i y * L.z)
      rw [map_mul, mul_assoc]
    right := L.right
    product := L.twisted_closed
    stable := L.stable }
  exact P

end Presentation

section LocalModulus
variable {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] {β : M ≅ M}

/-- Translation by a compact open subgroup preserves the modulus, by taking a
maximum on that subgroup. -/
private theorem modulus_local (hM : IsConnectedReductive M)
    (P : LeviChart (rationalTwist α) (rationalTwist β)) :
    IsLocallyConstant P.modulus := by
  obtain ⟨_, _, _, K, _, _, hK, _⟩ := HarishChandraSchwartz.rationalIwasawaCompactExistence F M hM
  have hmul (m y : rationalPoints M) : P.modulus (m * y) =
      P.modulus y * mulEquivHaarChar (P.AdU m) := by
    have he : P.adU (m * y) = (P.adU y).trans (P.AdU m) :=
      ContinuousMulEquiv.ext (P.adU_left m y)
    simp only [LeviChart.modulus, he, mulEquivHaarChar_trans]
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn ⟨1, K.one_mem⟩ P.continuous_modulus.continuousOn
  have hconst (m : rationalPoints M) (hm : m ∈ K) : mulEquivHaarChar (P.AdU m) = 1 := by
    have hle (z : rationalPoints M) (hz : z ∈ K) : P.modulus z ≤ P.modulus a := hmax hz
    apply le_antisymm
    · apply le_of_mul_le_mul_left _ (show 0 < P.modulus a from mulEquivHaarChar_pos _)
      rw [mul_one, ← hmul]
      exact hle _ (K.mul_mem hm ha)
    · apply le_of_mul_le_mul_left _ (show 0 < P.modulus (m⁻¹ * a) from mulEquivHaarChar_pos _)
      rw [mul_one, ← hmul, mul_inv_cancel_left]
      exact hle _ (K.mul_mem (K.inv_mem hm) ha)
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro y
  refine ⟨(fun z => z * y⁻¹) ⁻¹' K, K.isOpen.preimage (continuous_id.mul continuous_const),
    by simp, fun z hz => ?_⟩
  simpa only [inv_mul_cancel_right, hconst _ hz, mul_one] using hmul (z * y⁻¹) y
end LocalModulus

section Coordinates
variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The defining cocharacter controls both the radical action and the compact factor. -/
private theorem exists_presentation (A : MW.LeviSpace α) [IsAffine A.M.X.left]
    [LocallyOfFiniteType A.M.X.hom] (χ : (Gm 𝕊).toGrp ⟶ G)
    (hp : (Dynamic.parabolic χ).IsRepresentedBy A.i)
    (hm : SubgroupFunctor.range A.m = Dynamic.centralizer χ)
    (hχ : χ ≫ (adjointAt α A.origin.z).hom = χ) :
    ∃ D : Presentation α A.origin.actM, D.z = A.origin.z := by
  have := A.reductive.isAffineHom
  obtain ⟨U, r, hr, hmul⟩ := A.levi.exists_unipotentRadical
  have hru := hr.1.isClosedSubgroup.comp A.parabolic.isClosedSubgroup
  have : IsClosedImmersion (r ≫ A.i).hom.hom.left := hru
  have : IsAffineHom U.X.hom := by rw [← Over.w (r ≫ A.i).hom.hom]; infer_instance
  have : LocallyOfFiniteType U.X.hom := by rw [← Over.w (r ≫ A.i).hom.hom]; infer_instance
  have hu : (Dynamic.unipotent χ).IsRepresentedBy (r ≫ A.i) :=
    ⟨Over.mono_of_mono_left _, Dynamic.range_comp_radical_eq_unipotent_of_reductive
      A.reductive χ A.i hp r hr.1⟩
  let e (y : rationalPoints A.M) := adjointAt α (rationalPoints.map A.m y * A.origin.z)
  have he (y : rationalPoints A.M) : χ ≫ (e y).hom = χ := by
    have hc : rationalPoints.map A.m y ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
      rw [← hm]
      exact ⟨y, rfl⟩
    change χ ≫ α.hom ≫ (G.innerIso _).hom = χ
    rw [innerIso_mul_hom, ← Category.assoc α.hom, ← Category.assoc χ]
    exact (congrArg (fun f => f ≫ (G.innerIso (rationalPoints.map A.m y)).hom) hχ).trans
      (Dynamic.comp_innerIso_hom_eq_of_mem_centralizer χ hc)
  obtain ⟨_, _, _, K, hi, hν, hk, hpk⟩ :=
    HarishChandraSchwartz.rationalIwasawaCompactExistence F G A.reductive
  have hk' := HarishChandraSchwartz.isIwasawaPair_dynamicParabolic_of_minimal
    A.reductive hi hν hpk χ
  rw [SubgroupFunctor.rationalPoints_eq_range hp] at hk'
  refine ⟨{ P := A.P, U := U, incl := A.i, levi := A.l, radical := r,
            parabolic := A.parabolic, rational := A.levi, unipotent := hr,
            decomposition := hmul, z := A.origin.z, twist := ?_,
            action := fun y => Dynamic.unipotentAutomorphism hu (e y) (he y),
            square := fun y => Dynamic.unipotentAutomorphism_hom_comp hu (e y) (he y),
            K := K.toSubgroup, compact := hk, factor := ?_ }, rfl⟩
  · rw [← Category.assoc, A.origin.restrictM, Category.assoc, A.origin.restrictP, Category.assoc]
  · intro g
    obtain ⟨_, ⟨x, rfl⟩, k, hk₁, hg⟩ := hk' g
    refine ⟨leviComponent A.l r x, radicalComponent A.l r x, k, hk₁, ?_⟩
    have h := congrArg (rationalPoints.map A.i) (leviComponent_mul_radicalComponent A.l r x)
    rw [map_mul] at h
    rw [hg, ← h]
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem coordinates (A : MW.LeviSpace α) [IsAffine A.M.X.left]
    [LocallyOfFiniteType A.M.X.hom] (hα : FiniteGeometricOuterOrder α)
    (D : Presentation α A.origin.actM)
    (dg : Measure (rationalPoints G)) [dg.IsHaarMeasure]
    (dm : Measure (rationalPoints A.M)) [dm.IsHaarMeasure] :
    ∃ L : LeviCoordinates α A.origin.actM, L.z = D.z ∧ L.chart.Iwasawa dg dm := by
  let P := D.chart
  obtain ⟨_, ⟨du, hu, dk, hk, rfl⟩, h⟩ := P.exists_productHaar dg dm
  let C := P.parabolicChart (modulus_local D.rational.isConnectedReductive P) du dk
  refine ⟨{ reductive := A.reductive, finiteOrder := hα, leviOrder := A.outerOrder hα,
            P := D.P, U := D.U, incl := D.incl, levi := D.levi, radical := D.radical,
            parabolic := D.parabolic, rational := D.rational, unipotent := D.unipotent,
            decomposition := D.decomposition, z := D.z, twist := D.twist,
            chart := C, points := fun _ => rfl, origin := fun _ => rfl,
            range := rfl, action := D.action, square := D.square }, rfl, ?_⟩
  unfold IwasawaChart.IsIwasawaMeasure IwasawaChart.iwasawaMap at h
  simp only [mul_assoc] at h
  exact h

end Coordinates
open Endoscopy.Classification.PrincipalCuts
open private IntermediateSource.neutralEquiv IntermediateSource.rightHaar from
  Langlands.Stabilization.Local.WeightedPadic.IntermediateSourceProof
open private SourceChartNormalization.trivialOnRadical from
  Langlands.Stabilization.Local.WeightedPadic.SourceChartNormalizationProof

variable [CharZero F]

/-- Prescribe the neutral Haar measure by the ambient one whenever the two
regular loci overlap. Elsewhere any Haar measure suffices. -/
private theorem chooseNeutral (X : SourceSpace F) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (L : LeviCoordinates X.α α)
    (y : SimultaneousTransfer.Regular α) (m : RegularModel α y.val) :
    ∃ dh : Measure (neutralPoints m.i), dh.IsHaarMeasure ∧
      ∀ hy : y ∈ L.regular,
        ∃ e : neutralPoints m.i ≃ₜ* neutralPoints (X.D.model (L.ambient ⟨y, hy⟩)).i,
          (∀ a, (e a).val = L.chart.i a.val) ∧
          MeasurePreserving e dh (X.D.neutral (L.ambient ⟨y, hy⟩)).dh := by
  by_cases hy : y ∈ L.regular
  · let z := L.ambient ⟨y, hy⟩
    obtain ⟨e, he⟩ := IntermediateSource.neutralEquiv L ⟨y, hy⟩ m (X.D.model z)
    let ν := (X.D.neutral z).dh
    refine ⟨ν.map e.symm, e.symm.isHaarMeasure_map ν, fun _ => ⟨e, he, e.continuous.measurable, ?_⟩⟩
    rw [Measure.map_map (show Measurable e from e.continuous.measurable)
        (show Measurable e.symm from e.symm.continuous.measurable),
      show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  · let : LocallyCompactSpace (neutralPoints m.i) :=
      (OrbitalMeasures.neutral_closed y m).locallyCompactSpace
    exact ⟨Measure.haar, inferInstance, fun h => (hy h).elim⟩

/-- Extend the chosen neutral measures by the finite component counting convention. -/
private theorem measured (X : SourceSpace F) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom] (L : LeviCoordinates X.α α)
    (h : L.chart.Iwasawa X.D.dg Measure.haar) :
    ∃ D : Source α, D.Converges ∧ SourceRestriction L X.D D := by
  let model (y : SimultaneousTransfer.Regular α) := y.property.some
  choose dh hdh hL using fun y => chooseNeutral X L y (model y)
  have := IntermediateSource.rightHaar L.rational.isConnectedReductive
  let A := OrbitalMeasures.ofHaar Measure.haar model dh
  let D : Source α := {
    reductive := L.rational.isConnectedReductive
    finiteOrder := L.leviOrder
    ω := X.D.ω.comp L.chart.i.toMonoidHom
    continuous := X.D.continuous.comp L.chart.i.continuous
    dg := Measure.haar
    model := model
    le := fun y => neutral_le y (model y)
    neutral := A.neutral
    full := A.full
    components := A.components }
  have d := D.convergence semisimpleOrbitProper weightedIntegrable
  let Y : SourceSpace F := { G := G, α := α, D := D, d := d }
  exact ⟨D, d, h, rfl, SourceChartNormalization.trivialOnRadical X Y L,
    fun p => hL p.val p.property⟩

private theorem realization (X : SourceSpace F) (p : SimultaneousTransfer.Regular X.α) :
    ∃ (Y : SourceSpace F) (L : SourceLevi X Y),
      L.L.chart.j 1 = p.val ∧ EllipticAt Y.α 1 := by
  obtain ⟨A, χ, hz, hp, hm, hχ, he⟩ := existsLeviAt X.D.reductive p
  have := A.levi.isConnectedReductive.isAffineHom
  have := A.levi.isConnectedReductive.smooth
  have : IsAffine A.M.X.left := isAffine_of_isAffineHom A.M.X.hom
  obtain ⟨P, hP⟩ := exists_presentation A χ hp hm hχ
  obtain ⟨L, hL, hi⟩ := coordinates A X.D.finiteOrder P X.D.dg Measure.haar
  obtain ⟨D, d, hD⟩ := measured X L hi
  let Y : SourceSpace F := { G := A.M, α := A.origin.actM, D := D, d := d }
  refine ⟨Y, ⟨L, hD⟩, ?_, he⟩
  change L.chart.j 1 = p.val
  rw [L.origin, map_one, one_mul, hL, hP, hz]

end EllipticRealization

/-- Centralizing the split part of the regular stabilizer puts the given point
at the origin of an elliptic Levi chart with compatible measures. -/
theorem ellipticLevi : EllipticLevi := by
  intro F _ _ _ _ _ X hω p _ hp
  obtain ⟨Y, L, hz, he⟩ := EllipticRealization.realization X p
  have hr : Nonempty (RegularModel X.α (L.L.chart.j 1)) := hz.symm ▸ p.property
  have hs := leviSemisimpleDescent X.G Y.G X.α Y.α L.L 1 hr
  let q : L.L.regular := ⟨⟨1, L.L.regular_of_ambient 1 hs hr⟩, hr⟩
  refine ⟨Y, L, q, Subtype.ext hz, he, ?_⟩
  unfold AdmissibleCharacter
  rw [L.measures.character]
  refine ⟨fun g => hω.1 (L.L.chart.i g), ?_⟩
  intro z _ hfix
  apply hp
  change (rationalTwist X.α).conj (L.L.chart.i z) p.val = p.val
  rw [← hz, ← L.L.j_conj]
  apply congrArg L.L.chart.j
  change z⁻¹ * 1 * rationalPoints.mapEquiv Y.α z = 1
  rw [hfix, mul_one, inv_mul_cancel]

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
