import Langlands.Endoscopy.Weighted.LocalStabilizerChart
import Langlands.Endoscopy.Weighted.RationalLieStabilizer
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Langlands.Endoscopy.Weighted.ToralConjugationProof
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Absolute.ParabolicIntersectionTorusReduction

/-! # From the Levi endpoint to the ambient rational stabilizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Langlands.AlgebraicGeometry.PointTopology Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section

variable {G M T T' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffineHom M.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffine T.X.left] [IsAffine T'.X.left]

local instance stabChartPointTopology {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] :
    TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem points_compose {A B E : GroupScheme (Spec (CommRingCat.of F))}
    (p : A ⟶ B) (q : B ⟶ E) (z : rationalPoints A) :
    rationalPoints.map (p ≫ q) z = rationalPoints.map q (rationalPoints.map p z) :=
  (Category.assoc z p.hom.hom q.hom.hom).symm

/-- The closed Levi immersion detects infinitesimal equality. The containment
of the ambient stabilizer then makes the torus point map onto. -/
theorem LocalOrbit.ambient_stabilizer (i : M ⟶ G) (hi : IsClosedSubgroup i)
    (x : RationalLie.Space M)
    (inside : stabilizer (rationalPoints G) (Lie.targetMapLinear i F x) ≤ (rationalPoints.map i).range)
    (j : T ⟶ M) (hj : IsClosedSubgroup j) (hrep : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (f : T' ≅ T) :
    ∃ g : rationalPoints T' ≃ₜ* stabilizer (rationalPoints G) (Lie.targetMapLinear i F x),
      ∀ z, (g z).val = rationalPoints.map (f.hom ≫ j ≫ i) z := by
  let k := f.hom ≫ j ≫ i
  have hk : IsClosedSubgroup k := IsClosedSubgroup.iso_comp f (hj.comp hi)
  have : IsClosedImmersion k.hom.hom.left := hk
  have hem : Topology.IsClosedEmbedding (rationalPoints.map k) :=
    isClosedEmbedding_rationalPointMap F k.hom.hom
  obtain ⟨a, ha⟩ := (RationalLie.stabilizerStatement M x).2 j hj hrep
  let H := stabilizer (rationalPoints G) (Lie.targetMapLinear i F x)
  have hm (z : rationalPoints T') : rationalPoints.map k z ∈ H := by
    rw [mem_stabilizer_iff]
    unfold k
    rw [points_compose, points_compose, ← ha, ← target_smul,
      mem_stabilizer_iff.mp (a _).property]
  let b := (rationalPoints.map k).codRestrict H hm
  have hs : Function.Surjective b := by
    intro y
    obtain ⟨m, hm⟩ := inside y.property
    have : Mono i.hom.hom := hi.mono_overHom
    have hx : m ∈ stabilizer (rationalPoints M) x := by
      rw [mem_stabilizer_iff]
      apply Lie.targetMapLinear_injective i F
      rw [target_smul, hm]
      exact mem_stabilizer_iff.mp y.property
    obtain ⟨t, ht⟩ := a.surjective ⟨m, hx⟩
    refine ⟨rationalPoints.map f.inv t, Subtype.ext ?_⟩
    change rationalPoints.map (f.hom ≫ j ≫ i) (rationalPoints.map f.inv t) = y.val
    rw [← points_compose, Iso.inv_hom_id_assoc, points_compose, ← ha, ht]
    exact hm
  let e := MulEquiv.ofBijective b ⟨fun _ _ h => hem.injective (congrArg Subtype.val h), hs⟩
  have he : Topology.IsInducing e := Topology.IsInducing.subtypeVal.of_comp_iff.mp hem.isInducing
  exact ⟨{ e, e.toEquiv.toHomeomorphOfIsInducing he with }, fun _ => rfl⟩

end

variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}

local notation "K" => SeparableClosure F

local instance stabChartAffineExtension {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom M.X.hom] : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K)))

theorem localStabilizerChart (U : LocalLieFamily C e) : LocalStabilizerChartStatement U := by
  intro hw b X hx c
  obtain ⟨z, hz, hu, _, -, -, -, -, g, hg, -⟩ := U.represents b X hx
  let t := (U.orbit b).A.repr c
  let y := endpoint K C.M (U.y b) t
  let m := g * t.val⁻¹
  have he : adjoint C.M K m (extend K C.M y).val = adjoint C.M K g (extend K C.M (U.y b)).val := by
    change (g * t.val⁻¹) • (extend K C.M (endpoint K C.M (U.y b) t)).val =
      g • (extend K C.M (U.y b)).val
    rw [extend_endpoint, mul_smul, inv_smul_smul]
  have hf := full_of_pinning C.P hw C.weylM z.ξ z.x z.tangent hu
  rw [← hg, ← he] at hf
  obtain ⟨⟨T, j, hm, hj⟩, hc⟩ := toralConjugation C.M C.P.torus C.P.inclusion
    y m C.P.isMaximalTorus hf
  obtain ⟨d, hd, -⟩ := hc T j hj
  have : IsClosedImmersion j.hom.hom.left := hm.2.1
  let : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  refine ⟨T, j, C.L.weight.trans (chartPullback d), inferInstance, hm, hj, ?_, ?_⟩
  · have hp : PinnedChart S ρ π.proj C.P C.L.weight := by
      refine ⟨fun i => ⟨_, (C.L.index i).property, fun a => ?_⟩, C.levi.action⟩
      exact (DFunLike.congr_fun (C.L.reflection i).symm (C.L.weight a)).trans
        (C.L.conjugate_apply _ _)
    refine conjugateToralChart S ρ π.proj C.P C.L.weight hp T j hj.1
      (sectionOver K m) d hd y.toMul z.ξ ?_ X ?_
    · rw [← kernelBaseChangeEquiv_symm_adjoint_extend C.M m y, he, hg]
      apply (Lie.kernelBaseChangeEquiv F K C.M K).injective
      rw [MulEquiv.apply_symm_apply]
      exact Lie.kernelBaseChangeEquiv_target C.P.inclusion z.ξ
    · intro χ
      rw [← C.L.coordinates_apply X χ, ← hz]
      exact z.tangent _
  · intro T' _ f
    let p := C.parabolics.chart 0
    have hi : IsClosedSubgroup C.i := p.inclusion ▸
      p.levi.isClosedSubgroup.comp p.parabolic.isClosedSubgroup
    exact LocalOrbit.ambient_stabilizer C.i hi y ((U.orbit b).inside c) j hm.2.1 hj (CommGroupScheme.groupIso f)

end Langlands.Endoscopy.Weighted
