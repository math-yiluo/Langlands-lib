import Langlands.Automorphic.DivisionMemberSphericalZetaQuotientStatement
import Langlands.Representation.GodementJacquet.UnitaryOccurrenceCoefficients
import Langlands.Representation.Hecke.CornerDetermination
import Langlands.Representation.Unramified.SphericalFixedLineProof
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.TraceFormula.L2Factorization.FiniteClauses
import Langlands.TraceFormula.SphericalCoefficientTransport

/-! # The common spherical local occurrence of two division-algebra summands -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GodementJacquet Langlands.TraceFormula
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open Langlands.Automorphic.DiscreteHeckeIsolation

set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

private local instance sphericalOccurrenceUnitsAffine {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

private local instance sphericalOccurrenceUnitsSmooth {k B : Type} [Field k] [Ring B] [Algebra k B]
    {n : ℕ} (b : Module.Basis (Fin n) k B) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {p : Global.FinitePlace F} {r : ℕ}

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Gp" => PlaceGroupPoints F G (Sum.inr p)
local notation "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "LpA" => FiniteCompletion F p ⊗[F] A
local notation "M" => Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p)
local notation "Gm" => FiniteLocalGL F (r + 1) p
local notation "K" => Unramified.sphericalOpenSubgroup (CompletionPadic.padicField p) r
local notation "hK" => Unramified.sphericalOpenSubgroup_isCompact (CompletionPadic.padicField p) r
local notation "sphHaar" => Unramified.sphericalHaar (CompletionPadic.padicField p) r
local notation "chart" => FiniteAlgebraUnits.PlaceChart.splitChart A p r
local notation "level" => FiniteAlgebraUnits.PlaceChart.integralOpenSubgroup A p r

private local instance matrixTopology : TopologicalSpace Gm :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopology (r + 1)
private local instance matrixTopologicalGroup : IsTopologicalGroup Gm :=
  (CompletionPadic.padicField p).canonicalGeneralLinearTopologicalGroup (r + 1)
private local instance matrixMeasurable : MeasurableSpace Gm := borel Gm
private local instance matrixBorel : BorelSpace Gm := ⟨rfl⟩
private local instance sphericalHaar : (sphHaar).IsHaarMeasure :=
  Unramified.sphericalHaar_isHaar (CompletionPadic.padicField p) r

private local instance localPointTotallyDisconnected (v : Global.FinitePlace F) :
    TotallyDisconnectedSpace (PlaceGroupPoints F G (Sum.inr v)) :=
  FiniteAlgebraUnits.PlaceChart.totallyDisconnectedSpace A v

variable (hG : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))
  (s : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F p))
  (χ : Unramified.SphericalHeckeAlgebra (CompletionPadic.padicField p) r →ₐ[ℂ] ℂ)

local notation "RbG" => Rb F G hG
local notation "RaG" => RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "τ" => divisionL2LocalAction hG p s

set_option maxHeartbeats 2500000 in
private theorem occurrence_has_spherical_eigenvector
    (T : Submodule ℂ L₂) [CompleteSpace T]
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation RaG T)
    (hχ : HasSphericalHeckeCharacterOn τ T χ)
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gp V)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (j : V →ₗ[ℂ] T) (hj₀ : j ≠ 0)
    (hj : ∀ g v, j (ρ g v) = restrictAction RbG T (summand_invariant F G hG T hT)
      (ofPlace F G (.inr p) g) (j v)) :
    let π := ρ.comp (chart s).symm.toMonoidHom
    let hπ := UnitaryOccurrence.isAdmissible_comp (chart s).symm hρ
    ∃ v : fixedVectors π (K).toSubgroup, (v : V) ≠ 0 ∧
      ∀ a, Hecke.cornerAction sphHaar π hπ.1 K hK a v = χ a • v := by
  let π := ρ.comp (chart s).symm.toMonoidHom
  let hπ := UnitaryOccurrence.isAdmissible_comp (chart s).symm hρ
  have hirrπ := UnitaryOccurrence.isIrreducible_comp (chart s).symm.toMulEquiv hirr
  let c := chart s
  let P := restrictAction RbG T (summand_invariant F G hG T hT)
  let incl := (ofPlace F G (.inr p)).comp c.symm.toMonoidHom
  have hs : ∀ a, ∃ g b, a = incl g * b ∧ ∀ g', incl g' * b = b * incl g' := by
    intro a
    obtain ⟨g, b, hab, hb⟩ := IsotypicTrace.exists_split F G p a
    refine ⟨c g, b, ?_, fun g' => hb (c.symm g')⟩
    change a = ofPlace F G (.inr p) (c.symm (c g)) * b
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hab
  have hjπ : ∀ g v, j (π g v) = P (incl g) (j v) := fun g v => hj (c.symm g) v
  have hocc := unitaryOccurrenceCoefficients _ _ _ _ P incl π j
    (summand_restrict_inner F G hG T hT) hs
    (summand_restrict_irreducible F G hG T hT) hπ hirrπ hjπ hj₀
  have hact (g : Gm) (x : T) : ((P (incl g) x : T) : L₂) = τ g (x : L₂) := rfl
  obtain ⟨x, hxT, hx₀⟩ := hχ.1
  let xT : T := ⟨((x : smoothVectors τ) : L₂), hxT⟩
  have hxfix : xT ∈ UnitaryOccurrence.fixedSpace (P.comp incl) (K).toSubgroup := by
    refine UnitaryOccurrence.mem_fixedSpace.mpr (fun k hk => Subtype.ext ?_)
    change ((P (incl k) xT : T) : L₂) = (xT : L₂)
    rw [hact]
    exact congrArg Subtype.val (x.property ⟨k, hk⟩)
  have hnfix : UnitaryOccurrence.fixedSpace (P.comp incl) (K).toSubgroup ≠ ⊥ := by
    intro hbot
    have hzero : xT = 0 := by simpa only [hbot, Submodule.mem_bot] using hxfix
    exact hx₀ (Subtype.ext (Subtype.ext (congrArg (fun (t : T) => (t : L₂)) hzero)))
  obtain ⟨v, hvmem, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hocc.1 K hK hnfix)
  let vK : fixedVectors π (K).toSubgroup := ⟨v, hvmem⟩
  refine ⟨vK, hv₀, ?_⟩
  let j₀ := T.subtype.comp j
  have hj₀π : ∀ g v, j₀ (π g v) = τ g (j₀ v) := fun g v =>
    (congrArg Subtype.val (hjπ g v)).trans (hact g (j v))
  let J := smoothLift hπ.1 (j₀.intertwiningMap_of_isIntertwiningMap π τ hj₀π)
  let J₀ := fixedVectorsMap J (K).toSubgroup
  let val₂ (x : fixedVectors (smoothPart τ) (K).toSubgroup) : L₂ := x.val.val
  have hval (u : fixedVectors π (K).toSubgroup) : val₂ (J₀ u) = (j u : T).val := rfl
  have hjinj := injective_of_isIrreducible (P.comp incl) π hirrπ j hjπ hj₀
  have hJinj : Function.Injective J₀ := by
    intro u v huv
    have h := congrArg val₂ huv
    rw [hval, hval] at h
    exact Subtype.ext (hjinj (Subtype.ext h))
  intro a
  have hmem : val₂ (J₀ vK) ∈ T := hval vK ▸ (j vK : T).property
  have hJHecke : J₀ (Hecke.cornerAction sphHaar π hπ.1 K hK a vK) =
      smoothSphericalHeckeAction (p := p) (r := r) τ a (J₀ vK) :=
    Hecke.cornerAction_intertwiner sphHaar π hπ.1 K hK (isSmooth_smoothPart τ) J a vK
  have hTHecke := hχ.2 a (J₀ vK) hmem
  exact hJinj (hJHecke.trans (hTHecke.trans (map_smul J₀ (χ a) vK).symm))

private theorem fixedVectors_integralLevel_eq {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gp V) :
    fixedVectors ρ (level s).toSubgroup = fixedVectors (ρ.comp (chart s).symm.toMonoidHom) (K).toSubgroup := by
  ext v
  change (∀ g : (level s).toSubgroup, ρ g.val v = v) ↔
    (∀ g : (K).toSubgroup, ρ ((chart s).symm g.val) v = v)
  constructor
  · intro h g
    refine h ⟨(chart s).symm g.val, (FiniteAlgebraUnits.PlaceChart.mem_integralOpenSubgroup_iff A p r s _).mpr ?_⟩
    change (chart s) ((chart s).symm g.val) ∈ (K : Set Gm)
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact g.property
  · intro h g
    have hg := h ⟨chart s g.val, (FiniteAlgebraUnits.PlaceChart.mem_integralOpenSubgroup_iff A p r s _).mp g.property⟩
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hg

private theorem finrank_integralLevel_of_spherical {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ Gp V) (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (h0 : fixedVectors (ρ.comp (chart s).symm.toMonoidHom) (K).toSubgroup ≠ ⊥)
    (t : LpA ≃ₐ[FiniteCompletion F p] M) :
    Module.finrank ℂ (fixedVectors ρ (level t).toSubgroup) = 1 := by
  obtain ⟨a, ha⟩ := exists_conj_integralOpenSubgroup p r s t
  rw [ha, finrank_fixedVectors_conj_eq, fixedVectors_integralLevel_eq s ρ]
  let π := ρ.comp (chart s).symm.toMonoidHom
  have hπ := UnitaryOccurrence.isAdmissible_comp (chart s).symm hρ
  exact Hecke.finrank_fixedVectors_eq_one_of_corner_comm sphHaar π hπ.1 K hK
    (Unramified.sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField p) r)
    (UnitaryOccurrence.isIrreducible_comp (chart s).symm.toMulEquiv hirr) (hπ.2 K) h0

/-- Local occurrences with the same spherical character are equivalent, and their fixed
spaces are lines for the integral subgroup obtained from any split chart. -/
def DivisionMemberSphericalOccurrenceStatement : Prop :=
  ∀ (T T' : Submodule ℂ L₂) [CompleteSpace T] [CompleteSpace T'],
    ∀ (hT : Langlands.Analysis.IsIrreducibleSubrepresentation RaG T)
      (hT' : Langlands.Analysis.IsIrreducibleSubrepresentation RaG T'),
        HasSphericalHeckeCharacterOn τ T χ → HasSphericalHeckeCharacterOn τ T' χ →
        ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
          (ρ : Representation ℂ Gp V) (ρ' : Representation ℂ Gp W),
          IsAdmissible ρ → IsAdmissible ρ' → ρ.IsIrreducible → ρ'.IsIrreducible →
          ∀ (j : V →ₗ[ℂ] T) (j' : W →ₗ[ℂ] T'), j ≠ 0 → j' ≠ 0 →
          (∀ g v, j (ρ g v) = restrictAction RbG T (summand_invariant F G hG T hT)
            (ofPlace F G (.inr p) g) (j v)) →
          (∀ g w, j' (ρ' g w) = restrictAction RbG T' (summand_invariant F G hG T' hT')
            (ofPlace F G (.inr p) g) (j' w)) →
          Nonempty (ρ.Equiv ρ') ∧
          ∀ t : LpA ≃ₐ[FiniteCompletion F p] M,
            Module.finrank ℂ (fixedVectors ρ (level t).toSubgroup) = 1 ∧
            Module.finrank ℂ (fixedVectors ρ' (level t).toSubgroup) = 1

set_option maxHeartbeats 5500000 in
/-- Transfer the Hecke eigenspaces to the local occurrences, determine the models by the
common spherical corner character, and conjugate the fixed line to any other split chart. -/
theorem divisionMemberSphericalOccurrence : DivisionMemberSphericalOccurrenceStatement hG s χ := by
  intro T T' _ _ hT hT' hχ hχ' V W _ _ _ _ ρ ρ' hρ hρ' hirr hirr' j j' hj₀ hj₀' hj hj'
  obtain ⟨v, hv₀, hv⟩ := occurrence_has_spherical_eigenvector hG s χ T hT hχ ρ hρ hirr j hj₀ hj
  obtain ⟨w, hw₀, hw⟩ := occurrence_has_spherical_eigenvector hG s χ T' hT' hχ' ρ' hρ' hirr' j' hj₀' hj'
  have hvne : v ≠ 0 := fun h => hv₀ (congrArg Subtype.val h)
  have hwne : w ≠ 0 := fun h => hw₀ (congrArg Subtype.val h)
  let c := chart s
  have hπ := UnitaryOccurrence.isAdmissible_comp c.symm hρ
  have hπ' := UnitaryOccurrence.isAdmissible_comp c.symm hρ'
  obtain ⟨e⟩ := Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff sphHaar K hK
    hπ.1 (UnitaryOccurrence.isIrreducible_comp c.symm.toMulEquiv hirr)
    hπ'.1 (UnitaryOccurrence.isIrreducible_comp c.symm.toMulEquiv hirr') v w hv₀ hw₀ (by
      intro a
      rw [hv a, hw a]
      simp only [smul_eq_zero, hvne, hwne, or_false])
  have hV : fixedVectors (ρ.comp c.symm.toMonoidHom) (K).toSubgroup ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨v, v.property, hv₀⟩
  have hW : fixedVectors (ρ'.comp c.symm.toMonoidHom) (K).toSubgroup ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨w, w.property, hw₀⟩
  refine ⟨⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩, fun t =>
    ⟨finrank_integralLevel_of_spherical s ρ hρ hirr hV t,
      finrank_integralLevel_of_spherical s ρ' hρ' hirr' hW t⟩⟩
  intro g
  ext x
  have h := DFunLike.congr_fun (e.toIntertwiningMap.isIntertwining' (c g)) x
  change e (ρ (c.symm (c g)) x) = ρ' (c.symm (c g)) (e x) at h
  simp only [ContinuousMulEquiv.symm_apply_apply] at h
  exact h

end Langlands.Automorphic.DivisionHeckeClass
