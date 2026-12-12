import Langlands.Covering.CentralCoverConstantTermIdentitySummand
import Langlands.Covering.CentralCoverEisensteinRegularConvolution
import Langlands.Covering.CentralCoverPositiveTorusCommutation
import Langlands.Covering.CentralCoverStandardCosetShift
import Langlands.Covering.CentralCoverStandardRegularConstantTermPolynomial
import Langlands.Global.AdelicCuspidalTestAlgebra
import Langlands.Global.AdelicEisensteinHarishChandraEquations
import Langlands.Global.AdelicLocalFinitenessGroupData

/-! # The homogeneous equations of regular covering Eisenstein series -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Polynomial
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E} {K : Subgroup (AdelicGroupPoints F G)}
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  (hπ : IsFiniteCentralCovering π) (hK : IsIwasawaCompact p K) (φ : E → ℂ)

/-- In the regular convergence region the covering Eisenstein series solves
one admissible homogeneous system of convolution and translation equations,
with a fixed compact finite level and common growth on bounded parameter sets. -/
def CoverRegularEisensteinMainSystemStatement : Prop :=
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := ‹IsTopologicalGroup E›
  have := ‹IsAffineHom G.X.hom›
  IsConnectedReductive G → LeviSubgroup.IsGeometricUnipotentRadical iU →
  IsRationalLift π σ → IsUnipotentLift π σ _ jU →
  IsMaximalCompactSubgroup F G K →
  IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
    (K.comap (ofInfinite F G).toMonoidHom) rho φ →
  letI : Smooth G.X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := G.X.hom)
  let Δ := simpleRelativeRoots r.data.i r.data.ν
  ∃ (Ua : Δ → GroupScheme (Spec (CommRingCat.of F))) (_ : ∀ α, IsAffine (Ua α).X.left)
    (u : ∀ α, Ua α ⟶ G) (_ : ∀ α, IsClosedImmersion (u α).hom.hom.left)
    (t : Δ → AdelicGroupPoints F r.data.T.toGrp) (nZ : ℕ)
    (z : Fin nZ → AdelicGroupPoints F r.data.T.toGrp)
    (D : LocalFinitenessCoverData π σ r.data.i r.data.ν u t z),
    (∀ α, CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (u α)))) ∧
    ∃ (R₀ : ℝ) (L : Subgroup E), IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
        ∃ (X : CoverLocalFinitenessData E Δ nZ n ⊤), X.IsAdmissible π ∧
          (∀ i k, IsInfiniteSubgroupFinite π (K.comap (ofInfinite F G).toMonoidHom) (fun x => X.h i k x⁻¹)) ∧
          ∀ (W : Set (Fin n → ℂ)), Bornology.IsBounded W →
            ∃ R₁ : ℝ, ∀ R ≥ R₁, ∀ s ∈ W, r.IsRegularParameter hA hT R₀ (e s) →
              ∃ v : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L,
                v ∈ X.solutions hπ D rho hN hrho hsmooth hcalc R L ⟨s, trivial⟩ ∧
                UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L v =
                  eisensteinSeries hK π σ φ (e s)

attribute [local instance] StandardParabolicFamily.affineP StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

set_option maxHeartbeats 1300000 in
theorem coverRegularEisensteinMainSystem :
    CoverRegularEisensteinMainSystemStatement (iU := iU) (σ := σ) (jU := jU)
      rho hN hrho hsmooth hcalc r hA hT hπ hK φ := by
  classical
  intro hG hU hσ hjU hmax hφ
  let : Smooth G.X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := G.X.hom)
  let Δ := simpleRelativeRoots r.data.i r.data.ν
  let : Finite Δ := r.finite_simpleRoots.to_subtype
  let : Fintype Δ := Fintype.ofFinite _
  let fam := StandardParabolicFamily.ofMaximalSplitTorus hG r.data.i r.isCompatible.maximalSplit
    r.data.ν r.isCompatible.generic
  let Idx := StandardIndex F G fam.i fam.ν
  let rootIndex (α : Δ) : Idx := ⟨simpleRelativeRoots fam.i fam.ν \ {α.1}, Set.sdiff_subset⟩
  let u (J : Idx) := fam.iU J ≫ fam.p J
  have hclosed (J : Idx) : IsClosedSubgroup (u J) := fam.closedU J
  choose j hj using fun J : Idx => (coverUnipotentLift F G (fam.U J) (u J) (hclosed J)
    (fam.isUnipotentRadical J).1.isUnipotent (hclosed J).locallyOfFiniteType E π σ hπ hσ).exists
  have hCompact (J : Idx) :
      CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (u J))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (u J)
      (fam.isUnipotentRadical J).1.smooth (fam.isUnipotentRadical J).1.connectedSpace
      (fam.isUnipotentRadical J).1.isUnipotent
  obtain ⟨t, ht, htRoots, htPos, htLog⟩ :=
    exists_fundamentalCoweightPoints (F := F) hG r.isCompatible.maximalSplit r.isCompatible.generic
  obtain ⟨nZ, z, hz, hzRoots, hzIndep, hzSpan⟩ :=
    exists_centralSplitPoints (F := F) hG r.isCompatible.maximalSplit r.data.ν
  obtain ⟨torusLift, ⟨hcontLift, hLift⟩, _⟩ :=
    positiveRealTorusLift F G r.data.T r.data.i hT E π hπ
  let D : LocalFinitenessCoverData π σ r.data.i r.data.ν (fun α : Δ => u (rootIndex α)) t z :=
    ⟨⟨fun α => fam.range_radical_eq_standardUnipotent (rootIndex α),
        ht, htRoots, htPos, htLog, hz, hzRoots, hzIndep, hzSpan⟩,
      fun α => j (rootIndex α), fun α => hj (rootIndex α), torusLift, hcontLift, hLift⟩
  have hpoly (J : Idx) (y : PositiveRealTorus.intrinsicSubgroup F r.data.T)
      (hy : ∀ β ∈ J.val, Lie.characterValue β y.val = 1) :=
    coverStandardRegularConstantTermPolynomial (jV := j J) (l' := fam.l J)
      (jU := jU) (rho := rho) (hcalc := hcalc) r hA hT hK φ hG hU
      (fam.isCompatible J).parabolic (fam.isUnipotentRadical J) (fam.isCompatible J).levi
      J.val J.property (fam.isCompatible J).parabolic_eq (fam.isCompatible J).levi_eq
      hπ hσ hjU (hj J) hmax hrho hφ y.val y.property (torusLift y) (hLift y)
      (fun m g hg => (CoverStandardRadicalLifts.isLiftedLeviNormalizingPoint_of_positiveTorus hπ J y.val y.property hy
        (torusLift y) (hLift y)).2 g (by
          rw [hg, ← (fam.isCompatible J).levi_eq]
          exact ⟨m, rfl⟩))
  choose Rα kα rootsα hnα hdα hannα using fun α : Δ =>
    hpoly (rootIndex α) ⟨t α, ht α⟩ fun β hβ =>
      htRoots α ⟨β, hβ.1⟩ fun h => hβ.2 (Set.mem_singleton_iff.mpr (congrArg Subtype.val h))
  choose Rz kz rootsz hnz hdz hannz using fun j₀ : Fin nZ =>
    hpoly fam.top ⟨z j₀, hz j₀⟩ fun β hβ => hzRoots j₀ ⟨β, hβ⟩
  have hCTtop (f : E → ℂ) :
      coverSubgroupConstantTerm (fam.iU fam.top ≫ fam.p fam.top) (j fam.top) f = f := by
    let := hCompact fam.top
    apply coverSubgroupConstantTerm_eq_self
    intro x e
    have hx : x = 1 := by
      obtain ⟨y, hy⟩ := x
      apply Subtype.ext
      change y = 1
      change y ∈ (SubgroupFunctor.range (u fam.top)).carrier _ at hy
      rw [show SubgroupFunctor.range (u fam.top) =
        standardUnipotent fam.i fam.ν (simpleRelativeRoots fam.i fam.ν) from
          fam.range_radical_eq_standardUnipotent fam.top, standardUnipotent_simple_eq_bot] at hy
      exact Subgroup.mem_bot.mp hy
    rw [hx, map_one, one_mul]
  obtain ⟨Rc, L, hL, hLc, hc⟩ :=
    coverEisensteinRegularConvolution F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK
      rho hN hrho hsmooth hcalc φ hmax hφ
  let R₀ : ℝ := max Rc ((∑ α, |Rα α|) + ∑ j₀, |Rz j₀|)
  refine ⟨fun α => fam.U (rootIndex α), fun α => fam.affineU (rootIndex α),
    fun α => u (rootIndex α), fun α => hclosed (rootIndex α), t, nZ, z, D, fun α => hCompact (rootIndex α),
    R₀, L, hL, hLc, fun n e => ?_⟩
  obtain ⟨⟨I, m, k, b, c, hk, hb, hcdiff, hc0, hconv⟩, hgrowth⟩ := hc n e
  let X : CoverLocalFinitenessData E Δ nZ n ⊤ :=
    { Idx := I
      m := m
      h := k
      b := fun i j₀ s => b i j₀ s.val
      c := fun i s => c i s.val
      degree := kα
      D := fun α s => ∏ i, (X - C (rootsα α i (e s.val)))
      centralDegree := kz
      centralD := fun j₀ s => ∏ i, (X - C (rootsz j₀ i (e s.val))) }
  have hdeg {k₀ : ℕ} (c₀ : Fin k₀ → ℂ) : (∏ i, (Polynomial.X - C (c₀ i))).natDegree = k₀ := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (c₀ i)]
    simp
  have hmonic {k₀ : ℕ} (c₀ : Fin k₀ → ℂ) : (∏ i, (Polynomial.X - C (c₀ i))).Monic :=
    monic_prod_of_monic Finset.univ _ fun i _ => monic_X_sub_C (c₀ i)
  have hdiff {k₀ : ℕ} (c₀ : Fin k₀ → ComplexCharacterParameter F P → ℂ)
      (hc₀ : ∀ i, Differentiable ℂ (c₀ i ∘ e)) :
      IsEntirePolynomialFamily (fun s => ∏ i, (Polynomial.X - C (c₀ i (e s)))) :=
    IsEntirePolynomialFamily.prod _ fun i _ => IsEntirePolynomialFamily.X_sub_C (hc₀ i)
  have hX : X.IsAdmissible π := by
    refine ⟨fun i j₀ => (hk i j₀).1, fun i j₀ => isHolomorphicOn_opens_of_differentiable (hb i j₀),
      fun i => isHolomorphicOn_opens_of_differentiable (hcdiff i), fun s => hc0 s.val,
      fun α s => ⟨hmonic (fun i => rootsα α i (e s.val)), hdeg _⟩,
      fun α k₀ => isHolomorphicOn_opens_of_differentiable (hdiff (rootsα α) (fun i => hdα α i n e) k₀),
      fun j₀ s => ⟨hmonic (fun i => rootsz j₀ i (e s.val)), hdeg (fun i => rootsz j₀ i (e s.val)), ?_⟩,
      fun j₀ k₀ => isHolomorphicOn_opens_of_differentiable (hdiff (rootsz j₀) (fun i => hdz j₀ i n e) k₀)⟩
    change (∏ i, (Polynomial.X - C (rootsz j₀ i (e s.val)))).coeff 0 ≠ 0
    rw [coeff_zero_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa only [coeff_zero_eq_eval_zero, eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]
        using hnz j₀ i (e s.val)
  refine ⟨X, hX, fun i j₀ => (hk i j₀).2.2, fun W hW => ?_⟩
  obtain ⟨R₁, hR₁⟩ := hgrowth W hW
  refine ⟨R₁, fun R hR s hs hreg => ?_⟩
  have hregular (t₀ : ℝ) (ht₀ : t₀ ≤ R₀) : r.IsRegularParameter hA hT t₀ (e s) :=
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT ht₀ hreg
  have hcReg := hregular Rc (le_max_left _ _)
  obtain ⟨v, hv⟩ := hR₁ R hR s hs hcReg
  refine ⟨v, ?_, hv⟩
  change _ ∧ _ ∧ _
  rw [hv]
  refine ⟨hconv s hcReg, fun α => ?_, fun j₀ => ?_⟩
  · have hre := hregular (Rα α) (((le_abs_self _).trans (Finset.single_le_sum (f := fun β => |Rα β|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ α))).trans
        ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (le_max_right _ _)))
    exact hannα α (e s) hre ()
  · have hre := hregular (Rz j₀) (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |Rz i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j₀))).trans
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (le_max_right _ _)))
    have h := hannz j₀ (e s) hre ()
    rw [hCTtop] at h
    exact h

end Langlands.Covering.CentralCover
