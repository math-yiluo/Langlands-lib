import Langlands.Covering.CentralCoverCompactProfiles
import Langlands.Covering.CentralCoverConvolutionApproximation
import Langlands.Global.AdelicEisensteinFiniteCompactChangeProof
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.EisensteinEvaluationMatrix

/-! Right level and compact profiles of regular covering intertwining operators. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- Evaluation at finitely many points shows that a pointwise integral of a
finite-dimensional family stays in the same space. -/
private theorem integral_mem_finiteFunctionSpace {X Y : Type*} [MeasurableSpace X] {measure : Measure X}
    (W : Submodule ℂ (Y → ℂ)) [FiniteDimensional ℂ W] (f : X → Y → ℂ)
    (hf : ∀ x, f x ∈ W) (hint : ∀ y, Integrable (fun x => f x y) measure) :
    (fun y => ∫ x, f x y ∂measure) ∈ W := by
  classical
  obtain ⟨nodes, ev, hev⟩ := EisensteinJet.exists_evaluationEquiv W.subtype W.injective_subtype
  let b (i : Fin (Module.finrank ℂ W)) : W := ev.symm (Pi.single i 1)
  have he (x : X) : (∑ i, f x (nodes i) • b i) = (⟨f x, hf x⟩ : W) := by
    apply ev.injective
    simp only [map_sum, map_smul, b, ev.apply_symm_apply]
    funext j
    rw [hev]
    change (∑ i, f x (nodes i) • Pi.single i 1) j = f x (nodes j)
    simp [Pi.single_apply]
  have hRep : (fun y => ∫ x, f x y ∂measure) = ∑ i, (∫ x, f x (nodes i) ∂measure) • (b i).val := by
    funext y
    have hpoint (x : X) : f x y = ∑ i, f x (nodes i) * (b i).val y := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        using (congrArg (fun g : W => g.val y) (he x)).symm
    simp_rw [hpoint]
    rw [integral_finsetSum _ (fun i _ => (hint (nodes i)).mul_const _)]
    simp only [integral_mul_const, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hRep]
  exact W.sum_mem fun i _ => W.smul_mem _ (b i).property

variable {F : Type u} [Field F] [NumberField F]
  {G P M U Q M' V : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine Q.X.left] [IsAffine V.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] (iU : U ⟶ P) (l : M ⟶ P)
  {q : Q ⟶ G} [IsClosedImmersion q.hom.hom.left] (iV : V ⟶ Q)
  [IsClosedImmersion (iV ≫ q).hom.hom.left] (π' : Q ⟶ M')
  (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K) (hK' : IsIwasawaCompact q K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (σ : rationalSubgroup F G →* E)
  (jV : parabolicUnipotentImage F q iV →* E) (hπ : IsFiniteCentralCovering π)

local notation "Ki" => K.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
local notation "K̃" => infiniteSubgroupPreimage π Ki
local notation "Γ" => intertwiningRationalSubgroup F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "μ" => intertwiningMeasure F p iU (iV ≫ q) (innerAdelicPoint F G w)
local notation "Op" => intertwiningOperator hK hK' π σ iU l iV jV c π' w
local notation "lift" => jV.comp (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage F q iV))

omit [IsAffine Q.X.left] [IsAffine V.X.left] [IsClosedImmersion q.hom.hom.left]
  [IsClosedImmersion (iV ≫ q).hom.hom.left] [LocallyOfFiniteType G.X.hom]
  [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem coverIntertwiningIntegrand_compact_right (φ : E → ℂ)
    (lam : ComplexCharacterParameter F P) {b : E} (hb : π b ∈ K) (e : E) (t : LeftCosetSpace Γ) :
    intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam (e * b) t =
      hK.heightPower lam (π ((σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * e)) *
        φ ((σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * e * b) := by
  let y := (σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * e
  have hy : (σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * (e * b) = y * b :=
    (mul_assoc _ _ _).symm
  unfold intertwiningIntegrand
  rw [hy, parameterTwist, map_mul, hK.heightPower_mul_right lam _ hb, mul_comm]

/-- A compact finite right level and a finite space of archimedean compact profiles
for the inducing function work for the whole family of intertwining operators, with
profile preservation at every parameter of absolute convergence. -/
def CoverIntertwiningCompactProfilesStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := ‹IsClosedImmersion p.hom.hom.left›;
  have := ‹IsAffine P.X.left›;
  have := hπ
  IsMaximalCompactSubgroup F G K →
  ∀ (φ : E → ℂ), IsSmoothFunction π φ →
    (∃ L : Subgroup E, IsFiniteLevelSubgroup π L ∧ IsCompact (L : Set E) ∧
      ∀ lam, IsRightInvariantUnder L (Op φ lam)) ∧
    ∀ (W : Submodule ℂ (K̃ → ℂ)), FiniteDimensional ℂ W → HasCoverCompactProfiles Ki W φ →
      ∀ lam, (∀ e, Integrable (intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam e) μ) →
        HasCoverCompactProfiles Ki W (Op φ lam)

set_option maxHeartbeats 1500000 in
theorem coverIntertwiningCompactProfiles :
    CoverIntertwiningCompactProfilesStatement iU l iV π' w c hK hK' σ jV hπ := by
  intro hmax φ hφ
  constructor
  · obtain ⟨L₀, hL₀, hfix⟩ := hφ.2.2
    obtain ⟨U, hU, hL₀⟩ := hL₀.2
    let Kf := K.map (finite F G).toMonoidHom
    let Uk := (fun x : E => finite F G (π x)) ⁻¹' (Kf : Set (FiniteAdelicGroupPoints F G))
    have hUk : Uk ∈ 𝓝 (1 : E) :=
      ((IsMaximalCompactSubgroup.isOpen_finite F G K hmax).preimage
        ((finite F G).continuous.comp hπ.isCoveringMap.continuous)).mem_nhds (by
          change finite F G (π 1) ∈ Kf
          simp only [map_one]
          exact Kf.one_mem)
    obtain ⟨L, hL, hLc, hLU⟩ := exists_compactFiniteLevel_subset hπ (inter_mem hU hUk)
    refine ⟨L, hL, hLc, fun lam b hb e => ?_⟩
    have hb₀ := hL₀ b (hLU hb).1 (hL.1 b hb)
    have hbK : π b ∈ K := by
      obtain ⟨g, hg, he⟩ := (show finite F G (π b) ∈ Kf from (hLU hb).2)
      have hbf : ofFinite F G (finite F G (π b)) = π b := by
        apply (split F G).injective
        simp only [split_apply, infinite_ofFinite, finite_ofFinite, hL.1 b hb]
      rw [← hbf, ← he]
      exact ((hmax.mem_iff g).mp hg).2
    unfold intertwiningOperator intertwiningIntegral
    rw [map_mul, hK'.heightPower_mul_right _ _ hbK]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by
      rw [coverIntertwiningIntegrand_compact_right iU iV w hK σ jV φ lam hbK e t, hfix b hb₀]
      exact mul_comm _ _
  · intro W hW hφW lam hint e
    let f (t : LeftCosetSpace Γ) (b : K̃) :=
      intertwiningIntegrand hK π σ iU (iV ≫ q) lift w φ lam (e * b) t
    have hComp (b : K̃) : π b.val ∈ K := by
      obtain ⟨k, hk, hkb⟩ := b.property
      rw [← hkb]
      exact hk
    have hf (t : LeftCosetSpace Γ) : f t ∈ W := by
      let y := (σ (rationalInnerPoint F G w))⁻¹ * lift (Quotient.out t) * e
      have he : f t = hK.heightPower lam (π y) • (fun b : K̃ => φ (y * b)) :=
        funext fun b => coverIntertwiningIntegrand_compact_right iU iV w hK σ jV φ lam (hComp b) e t
      rw [he]
      exact W.smul_mem _ (hφW y)
    have hmem := integral_mem_finiteFunctionSpace W f hf (fun b => hint (e * b))
    have hOp : (fun b : K̃ => Op φ lam (e * b)) =
        hK'.heightPower (-weylParameter l c π' lam) (π e) • (fun b => ∫ t, f t b ∂μ) := by
      funext b
      unfold intertwiningOperator intertwiningIntegral
      rw [map_mul, hK'.heightPower_mul_right _ _ (hComp b)]
      rfl
    rw [hOp]
    exact W.smul_mem _ hmem

end Langlands.Covering.CentralCover
