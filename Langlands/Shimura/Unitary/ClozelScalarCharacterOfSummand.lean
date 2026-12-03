import Langlands.Shimura.Unitary.ClozelUnitaryScalarSigns
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.Global.AdelicL2FiniteVectorDensity

/-! # The scalar Hecke character of a unitary automorphic summand -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)

section CentralInvolutions

variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : Representation ℂ G H} (W : Subrepresentation π) (hW : IsClosedIrreducible W)

include hW in
private theorem scalar_of_central_involution {a : G} (ha : a ^ 2 = 1)
    (hc : ∀ g : G, Commute a g) (hcont : Continuous (π a)) :
    ∃ c : ℂˣ, ∀ v ∈ W.toSubmodule, π a v = (c : ℂ) • v := by
  let P := LinearMap.ker (π a - LinearMap.id)
  have hP (v : H) : v ∈ P ↔ π a v = v := sub_eq_zero
  let Z : Subrepresentation π :=
    { toSubmodule := W.toSubmodule ⊓ P
      apply_mem_toSubmodule := fun g v hv => by
        refine ⟨W.apply_mem_toSubmodule g hv.1, (hP _).mpr ?_⟩
        have h := congrArg (fun f : Module.End ℂ H => f v) ((hc g).map π).eq
        change π a (π g v) = π g (π a v) at h
        rw [h, (hP _).mp hv.2] }
  have hZset : (Z.toSubmodule : Set H) = (W.toSubmodule : Set H) ∩ {v | π a v = v} :=
    Set.ext fun v => and_congr_right (fun _ => hP v)
  have hZc : IsClosed (Z.toSubmodule : Set H) := by
    rw [hZset]
    exact hW.2.1.inter (isClosed_eq hcont continuous_id)
  have hZW : Z.toSubmodule ≤ W.toSubmodule := inf_le_left
  rcases hW.2.2 Z hZW hZc with hzero | hall
  · refine ⟨-1, fun v hv => ?_⟩
    have hinv : π a (π a v) = v := by
      rw [← Module.End.mul_apply, ← map_mul, ← pow_two, ha, map_one, Module.End.one_apply]
    have hvZ : v + π a v ∈ Z.toSubmodule := by
      refine ⟨W.toSubmodule.add_mem hv (W.apply_mem_toSubmodule a hv), (hP _).mpr ?_⟩
      rw [map_add, hinv, add_comm]
    have h := (Submodule.mem_bot (R := ℂ)).mp (hzero ▸ hvZ)
    simpa only [Units.val_neg, Units.val_one, neg_smul, one_smul] using eq_neg_of_add_eq_zero_right h
  · refine ⟨1, fun v hv => ?_⟩
    have hvZ : v ∈ Z.toSubmodule := hall.symm ▸ hv
    simpa only [Units.val_one, one_smul] using (hP v).mp hvZ.2

variable {Q : Type} [CommGroup Q] [TopologicalSpace Q]
  (a : Q →* G) (ha : ∀ q : Q, q ^ 2 = 1) (hz : ∀ q g, Commute (a q) g)
  (hπ : ∀ g : G, Continuous (π g)) (hπa : ∀ v : H, Continuous (fun q : Q => π (a q) v))

include hW ha hz hπ hπa in
private theorem exists_centralInvolutionCharacter :
    ∃ ε : Q →ₜ* ℂˣ, ∀ q v, v ∈ W.toSubmodule → π (a q) v = (ε q : ℂ) • v := by
  classical
  have hscale (q : Q) : ∃ c : ℂˣ, ∀ v ∈ W.toSubmodule, π (a q) v = (c : ℂ) • v :=
    scalar_of_central_involution W hW
      (by rw [← map_pow a, ha q, map_one]) (hz q) (hπ (a q))
  choose ε hε using hscale
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff W.toSubmodule).mp hW.1
  have hinj {s t : ℂˣ} (he : (s : ℂ) • v = (t : ℂ) • v) : s = t :=
    Units.ext (smul_left_injective ℂ hne he)
  let ε₀ : Q →* ℂˣ :=
    { toFun := ε
      map_one' := hinj (by simpa only [map_one, Module.End.one_apply, Units.val_one, one_smul]
        using (hε 1 v hv).symm)
      map_mul' := fun q q' => hinj (by
        have h := hε (q * q') v hv
        rw [map_mul a, map_mul π, Module.End.mul_apply, hε q' v hv, map_smul,
          hε q v hv, smul_smul, mul_comm] at h
        exact h.symm) }
  have hcont : Continuous ε := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    let L := innerSL ℂ v
    have hL : L v ≠ 0 := inner_self_ne_zero.mpr hne
    refine ((L.continuous.comp (hπa v)).div_const (L v)).congr ?_
    intro q
    change L (π (a q) v) / L v = (ε q : ℂ)
    rw [hε q v hv, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hL]
  exact ⟨⟨ε₀, hcont⟩, hε⟩

end CentralInvolutions

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Ω" => rootsOfUnity 2 (Adeles ℚ)
local notation "dq" => canonicalMeasure ℚ U
local notation "H" => Lp ℂ 2 dq

local notation "π[" h "]" => canonicalL2RightAction ℚ U centralSplitTorusCharacter.{0} h

private theorem central_principal_action (hU : IsConnectedReductive U)
    (a : Uₐ) (ha : a ∈ AdelicGroupPoints.rationalSubgroup ℚ U)
    (hc : ∀ u, Commute a u) (f : H) : π[hU] a f = f := by
  let Γ := canonicalRationalSubgroup ℚ U
  have ha' : a ∈ Γ :=
    (principal_le_rationalSubgroup ℚ U (canonicalRestrictionTorus ℚ U)
      (canonicalRestrictionComponent ℚ U)) ha
  have hr (q : CanonicalQuotient ℚ U) : LeftCosetSpace.rightTranslate Γ a q = q := by
    refine Quotient.inductionOn q (fun x => ?_)
    change LeftCosetSpace.rightTranslate Γ a (LeftCosetSpace.mk Γ x) = LeftCosetSpace.mk Γ x
    rw [LeftCosetSpace.rightTranslate_mk, ← (hc x).eq]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨a, ha'⟩ x
  apply Lp.ext
  have hh := coeFn_rationalQuotientL2RightTranslate ℚ U dq
    (canonicalMeasure_rightInvariant ℚ U centralSplitTorusCharacter hU) a f
  refine hh.trans (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (fun p : CanonicalQuotient ℚ U => f p) (hr q)

/-- The unitary summand determines a continuous character of the square-one
scalar ideles, with trivial action of the principal signs. -/
theorem exists_clozelUnitaryScalarSignCharacter (hU : IsConnectedReductive U)
    (T : Subrepresentation π[hU])
    (hT : IsClosedIrreducible T) :
    ∃ ε : Ω →ₜ* ℂˣ,
      (∀ a v, v ∈ T.toSubmodule → π[hU] (D.clozelUnitaryScalarSigns a) v = (ε a : ℂ) • v) ∧
      ∀ (a : ℚˣ) (ha : a ^ 2 = 1), ε ⟨diagonalUnits ℚ a, by
        change (diagonalUnits ℚ a) ^ 2 = 1
        rw [← map_pow, ha, map_one]⟩ = 1 := by
  let z := D.clozelUnitaryScalarSigns
  have hπ (g : Uₐ) : Continuous (π[hU] g) := (canonicalL2BoundedRightAction hU g).continuous
  have hπz (v : H) : Continuous (fun a : Ω => π[hU] (z a) v) :=
    (continuous_canonicalL2RightAction_orbit hU v).comp z.continuous
  obtain ⟨ε, hε⟩ := exists_centralInvolutionCharacter T hT z.toMonoidHom
    (fun a => Subtype.ext a.property) D.clozelUnitaryScalarSigns_commute hπ hπz
  refine ⟨ε, hε, fun a ha => ?_⟩
  let x : Ω := ⟨diagonalUnits ℚ a, by
    change (diagonalUnits ℚ a) ^ 2 = 1
    rw [← map_pow, ha, map_one]⟩
  have hx : z x ∈ AdelicGroupPoints.rationalSubgroup ℚ U :=
    ⟨D.clozelUnitaryScalarSignPoints (CommAlgCat.of ℚ ℚ) (⟨a, ha⟩ : rootsOfUnity 2 ℚ),
      (D.clozelUnitaryScalarSigns_diagonal ⟨a, ha⟩).symm⟩
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff T.toSubmodule).mp hT.1
  have h := hε x v hv
  change π[hU] (z x) v = (ε x : ℂ) • v at h
  rw [D.central_principal_action hU (z x) hx (D.clozelUnitaryScalarSigns_commute x) v] at h
  exact Units.ext (smul_left_injective ℂ hne (h.symm.trans (one_smul ℂ v).symm))

/-- The normalized scalar Hecke character agrees with the action on the
scalar-unitary intersection of the chosen unitary automorphic summand. -/
theorem exists_clozelScalarCharacter_of_summand (hU : IsConnectedReductive U)
    (T : Subrepresentation π[hU])
    (hT : IsClosedIrreducible T) :
    ∃ (e : ℕ) (χ : HeckeCharacter ℚ), e ≤ 1 ∧
      (∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
        RationalIdeleSign.complexOfRealUnit t ^ e) ∧
      (∀ x : Ideles ℚ, ‖(χ.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ e) ∧
      (∀ (s : AdelicGroupPoints ℚ S₀) (u : Uₐ), unitary u = scalar s →
        ∀ v ∈ T.toSubmodule, π[hU] u v = (clozelScalarHeckeCharacterOnPoints χ s : ℂ) • v) := by
  obtain ⟨ε, hε, hpr⟩ := D.exists_clozelUnitaryScalarSignCharacter hU T hT
  obtain ⟨e, χ, he, _, hsign, hinf, hnorm⟩ := RationalIdeleSign.exists_scalarHeckeCharacter ε hpr
  refine ⟨e, χ, he, hinf, hnorm, fun s u hu v hv => ?_⟩
  obtain ⟨a, ha, hu⟩ := D.clozelUnitaryScalarSigns_of_eq s u hu
  have heq : χ.onIdeles (clozelScalarAdelicEquiv s) = ε a := ha ▸ hsign a
  change π[hU] u v = (χ.onIdeles (clozelScalarAdelicEquiv s) : ℂ) • v
  rw [← hu, heq]
  exact hε a v hv

end Langlands.Shimura.CentralSimpleUnitaryData
