import Langlands.Covering.KazhdanPatterson.KPCoverBorelWeylParameters
import Langlands.Covering.CentralCoverIntertwiningRightLevi
import Langlands.Covering.CentralCoverSmoothEisensteinStatements
import Langlands.GroupScheme.Reductive.GeneralLinearNormalizer
import Langlands.Global.AdelicIntertwiningRepresentativeProof
import Langlands.Global.AdelicSelfWeylParameters

/-! # Rational Weyl representatives for the standard Borel -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Covering.CentralCover
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint innerAdelicPoint_eq_rational)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option maxRecDepth 2048

namespace Langlands.KazhdanPatterson

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "𝕜" => CommRingCat.of K
local notation "G" => kpLinearScheme K r
local notation "fam" => family K r
local notation "B" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P fam B
local notation "M" => StandardParabolicFamily.M fam B
local notation "pStd" => StandardParabolicFamily.p fam B
local notation "lStd" => StandardParabolicFamily.l fam B
local notation "uStd" => StandardParabolicFamily.iU fam B
local notation "t" => StandardParabolicFamily.torus fam B
local notation "iD" => diagonalTorus (Fin r) 𝕜
local notation "S" => Over.mk (𝟙 (Spec 𝕜))

private local instance kpLinearScheme_locallyOfFiniteType : LocallyOfFiniteType (G).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelTorus_isIso : IsIso t := by
  let J₀ : StandardIndex K G (fam).i (fam).ν := ⟨∅, Set.empty_subset _⟩
  have hj : B = J₀ := Subtype.ext (kpBorelIndex_val K r)
  change (fun I : StandardIndex K G (fam).i (fam).ν => IsIso ((fam).torus I)) B
  rw [hj]
  let e := Standard.splitMinimalLeviIso (fam).i (fam).ν (fam).connectedReductive (fam).maximalSplit
    (fam).generic (isMaximalTorus_diagonalTorus (n := Fin r) K)
  have he : e.hom = (fam).torus J₀ :=
    Standard.splitMinimalLeviIso_hom (fam).i (fam).ν (fam).connectedReductive (fam).maximalSplit
      (fam).generic (isMaximalTorus_diagonalTorus (n := Fin r) K)
  change IsIso ((fam).torus J₀)
  rw [← he]
  infer_instance

/-- A rational Weyl conjugation of the standard Borel Levi uses the Levi map
of a permutation and differs from its point by a rational Levi point on the right. -/
def KPBorelWeylRepresentativeStatement (w : S ⟶ (G).X) (c : M ⟶ M) : Prop :=
  IsWeylConjugation pStd lStd pStd lStd w c →
    ∃ (s : Equiv.Perm (Fin r)) (z : S ⟶ (M).X),
      c = kpBorelLeviWeylMap K r s ∧
      w = permPoint 𝕜 s * (z ≫ (lStd ≫ pStd).hom.hom)

omit [NumberField K] in
/-- The diagonal torus determines the permutation and the rational Levi coset. -/
theorem kpBorelWeylRepresentative {w : S ⟶ (G).X} {c : M ⟶ M} :
    KPBorelWeylRepresentativeStatement (K := K) (r := r) w c := by
  intro hw
  let := hw.isIso
  let a := asIso t
  let τ := CommGroupScheme.isoOfGroupIso (a ≪≫ (asIso c).symm ≪≫ a.symm)
  have hD : t ≫ lStd ≫ pStd = iD := (fam).torus_comp B
  have hn : IsNormalizingPoint iD w τ := by
    change iD ≫ ((G).innerIso w).hom = (t ≫ inv c ≫ inv t) ≫ iD
    rw [← hD]
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using
      congrArg (fun f => t ≫ f) hw.inv_comp_eq_self.symm
  obtain ⟨s, hs⟩ := exists_perm_of_isNormalizingPoint hn
  have ht := congrArg (fun f => CommGroupScheme.groupHom f ≫ t) hs
  change (t ≫ c ≫ inv t) ≫ t = _ at ht
  have hc : c = kpBorelLeviWeylMap K r s := by
    apply (cancel_epi t).mp
    rw [torus_comp_kpBorelLeviWeylMap]
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using! ht
  have hparam : weylParameter (F := K) lStd (kpBorelLeviWeylMap K r s)
      (kpBorelLeviProjection K r) = weylParameter lStd c (kpBorelLeviProjection K r) := by
    rw [hc]
  obtain ⟨z, hz⟩ := (isWeylConjugation_kpBorelLeviWeylMap K r s).exists_levi_of_weylParameter_eq
    (fam).connectedReductive ((fam).isCompatible B).parabolic ((fam).isCompatible B).levi
    (levi_comp_kpBorelLeviProjection K r) hw hparam
  exact ⟨s, z, hc, hz⟩

private theorem rationalLeviLift_mem {F : Type u} [Field F] [NumberField F]
    {G' P' M' : GroupScheme (Spec (CommRingCat.of F))} {E : Type v} [Group E]
    (p : P' ⟶ G') (l : M' ⟶ P') (σ : rationalSubgroup F G' →* E)
    (z : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ M'.X) :
    σ (rationalInnerPoint F G' (z ≫ (l ≫ p).hom.hom)) ∈
      ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G')).map σ := by
  let zF : RationalGroupPoints F M' :=
    M'.constantPoint z ((algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F F)))
  refine ⟨rationalInnerPoint F G' (z ≫ (l ≫ p).hom.hom), ⟨zF, ?_⟩, rfl⟩
  change map F M' G' (l ≫ p) (rational F M' zF) =
    innerAdelicPoint F G' (z ≫ (l ≫ p).hom.hom)
  rw [innerAdelicPoint_eq_rational, ← constantPoint_comp (l ≫ p) z]
  exact DFunLike.congr_fun (rational_naturality F M' (l ≫ p)) zF

section Cover

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "UStd" => StandardParabolicFamily.U fam B
local notation "NStd" => parabolicUnipotentImage K pStd uStd

private local instance kpBorel_affine : IsAffine (P).X.left :=
  isAffine_left_of_isClosedSubgroup K pStd (by unfold IsClosedSubgroup; infer_instance)

private local instance kpBorelRadical_closed : IsClosedImmersion (uStd ≫ pStd).hom.hom.left := by
  infer_instance

private local instance kpBorelRadical_affine : IsAffine (UStd).X.left :=
  isAffine_left_of_isClosedSubgroup K (uStd ≫ pStd) kpBorelRadical_closed

variable {E : Type v} [Group E] [TopologicalSpace E]

local notation "borelOp" => intertwiningOperator (F := K) («G» := G) (p := pStd) (q := pStd)
local notation "borelCover" => parabolicCoverSubgroup (F := K) («G» := G) (p := pStd)

/-- In the standard Borel the rational representative and its permutation
give the same conjugation of the inducing subgroup and the same normalized operator. -/
def KPCoverBorelWeylRepresentativeStatement
    (π : E →* AdelicGroupPoints K G) (σ : rationalSubgroup K G →* E)
    {C : Subgroup (AdelicGroupPoints K G)}
    (hC : IsIwasawaCompact pStd C) (j : NStd →* E)
    (w : S ⟶ (G).X) (c : M ⟶ M) (H : Subgroup E) (χ : H →* ℂˣ) : Prop :=
  IsRationalLift (F := K) («G» := G) π σ → IsUnipotentLift (F := K) («G» := G) π σ NStd j →
    IsWeylConjugation (F := K) («G» := G) pStd lStd pStd lStd w c →
    IsCoverTorusInducingCharacter (F := K) («G» := G) π pStd lStd σ H χ →
    ∃ s : Equiv.Perm (Fin r),
      (∀ x : H,
        MulAut.conj (σ (rationalInnerPoint K G w)) (x : E) =
          MulAut.conj (σ (rationalInnerPoint K G (permPoint 𝕜 s))) (x : E)) ∧
      ∀ φ : E → ℂ, Langlands.Covering.CentralCover.IsLeftInvariantUnder (borelCover σ uStd lStd j) φ →
        borelOp hC hC π σ uStd lStd uStd j c
            (kpBorelLeviProjection K r) w φ =
          borelOp hC hC π σ uStd lStd uStd j (kpBorelLeviWeylMap K r s)
            (kpBorelLeviProjection K r) (permPoint 𝕜 s) φ

theorem kpCoverBorelWeylRepresentative
    {π : E →* AdelicGroupPoints K G} {σ : rationalSubgroup K G →* E}
    {C : Subgroup (AdelicGroupPoints K G)}
    {w : S ⟶ (G).X} {c : M ⟶ M}
    {H : Subgroup E} {χ : H →* ℂˣ}
    (hC : IsIwasawaCompact pStd C) (j : NStd →* E) :
    KPCoverBorelWeylRepresentativeStatement (K := K) (r := r) π σ (C := C) hC j w c H χ := by
  intro hσ hj hw hχ
  obtain ⟨s, z, -, hz⟩ := kpBorelWeylRepresentative (K := K) (r := r) hw
  let a := σ (rationalInnerPoint K G (permPoint 𝕜 s))
  let b := σ (rationalInnerPoint K G (z ≫ (lStd ≫ pStd).hom.hom))
  have hb : b ∈ H := hχ.2.2.2.1 (rationalLeviLift_mem pStd lStd σ z)
  have hbC : b ∈ Subgroup.centralizer (H : Set E) := by
    have hb' := hb
    rw [← hχ.2.1] at hb'
    exact hb'.2
  refine ⟨s, fun x => ?_, fun φ hφ => ?_⟩
  · have hxb := Subgroup.mem_centralizer_iff.mp hbC x x.property
    rw [hz, rationalInnerPoint_mul, map_mul]
    change (a * b) * (x : E) * (a * b)⁻¹ = a * (x : E) * a⁻¹
    calc
      _ = a * (b * (x : E) * b⁻¹) * a⁻¹ := by group
      _ = _ := by rw [← hxb, mul_inv_cancel_right]
  · obtain ⟨hw', _, hop⟩ := coverIntertwiningRightLeviRepresentative K G P M
      UStd P M UStd pStd uStd lStd pStd uStd lStd
      (kpBorelLeviProjection K r) (permPoint 𝕜 s) (kpBorelLeviWeylMap K r s) z
      (isWeylConjugation_kpBorelLeviWeylMap K r s) ((fam).isCompatible B).levi
      ((fam).isUnipotentRadical B) E π σ j j hσ hj C hC hC φ hφ
    rw [← hz] at hw'
    have hclosed : IsClosedSubgroup (lStd ≫ pStd) :=
      ((fam).isCompatible B).levi.isClosedSubgroup.comp ((fam).isCompatible B).parabolic.isClosedSubgroup
    let : Mono (lStd ≫ pStd).hom.hom.left := hclosed.mono
    let : Mono (lStd ≫ pStd).hom.hom := Over.mono_of_mono_left _
    let : Mono (lStd ≫ pStd) :=
      (Grp.forget _).mono_of_mono_map (inferInstanceAs (Mono (lStd ≫ pStd).hom.hom))
    have hcc : kpBorelLeviWeylMap K r s ≫ ((M).innerIso z).inv = c := by
      apply (cancel_mono (lStd ≫ pStd)).mp
      exact hw'.comp_eq.trans hw.comp_eq.symm
    funext lam e
    simpa only [← hz, hcc] using hop lam e

end Cover

end Langlands.KazhdanPatterson
