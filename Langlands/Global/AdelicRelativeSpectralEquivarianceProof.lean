import Langlands.Global.AdelicRelativeSpectralPacket

/-! # Equivariance of the relative spectral transform -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 2000000
set_option maxHeartbeats 16000000

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace RelativeSpectralData

variable {F : Type} [fF : Field F] [nfF : NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [afG : IsAffineHom G.X.hom] [agG : IsAffine G.X.left] [lfG : LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {I : Type} [fiI : Fintype I]
  {M : I → GroupScheme (Spec (CommRingCat.of F))}
  [maM : ∀ i, IsAffine (M i).X.left] [mlM : ∀ i, LocallyOfFiniteType (M i).X.hom]
  {X : ∀ i, InducingParabolic D (M i)} (S : RelativeSpectralData X)
  {ρ : ∀ i, RealCharacterParameter F (X i).P → Representation ℂ (AdelicGroupPoints F G) (X i).Space}

local notation "H" => AdelicGroupPoints F G

open RestrictionSplitCentre ImaginaryAction

local notation "dh" => (Measure.haar : Measure H)
local notation "L" => Lp ℂ 2 (canonicalMeasure F G)
local notation "R" => canonicalL2RightAction F G centralSplitTorusCharacter D.hG

set_option backward.isDefEq.respectTransparency true
-- Specialize the dependent constructors with the same instances as the input
-- data, keeping the chosen isometry at the named family-space type.
theorem exists_transform : ∃ Ebar, S.IsTransform Ebar := by
  have h := relativeSpectralTransform F G D.hG I (fun i => (X i).P) M (fun i => (X i).U)
    (fun i => (X i).A) (fun i => (X i).p) (fun i => (X i).iU) (fun i => (X i).l)
    (fun i => (X i).a) (fun i => (X i).r) (fun i => (X i).hA) (fun i => (X i).hT)
    (fun i => (X i).π) (fun i => (X i).hUR) (fun i => (X i).hMul) (fun i => (X i).hπ)
    D.K (fun i => (X i).hK) D.rho D.hsmooth D.hcalc D.hmax D.hrho
    S.P₀ S.p₀ S.minimal S.iwasawa S.standard (fun i => (X i).μM) (fun i => (X i).hμM)
    (fun i => (X i).n) (fun i => (X i).e) (fun i => (X i).β) (fun i => (X i).hβ)
    S.eG S.κ S.hκ S.m S.er S.centre S.chart S.T S.w S.cw S.weyl S.inj S.surj S.associated
    S.τ S.coord S.hτ S.Mop S.hMop
  let Ebar : S.Families →ₗᵢ[ℂ] L := h.choose
  refine Exists.intro Ebar ?_
  let mk := @IsTransform.mk
  have hmk := @mk F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar
  refine hmk ?_ ?_ ?_
  · exact h.choose_spec.1
  · exact h.choose_spec.2.1
  · exact h.choose_spec.2.2

variable {A : Representation ℂ (AdelicGroupPoints F G) S.Families}
  {Ebar : S.Families →ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G)}

private theorem translate_packet (hN : 0 < D.N) (hE : S.IsTransform Ebar)
    (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (ha : ∀ Φ, Continuous fun y => A y Φ)
    (hf : ∀ y (Φ : S.Families) i, ∀ᵐ x ∂spectralMeasure (S.m i),
      (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x))
    {k : I → ℕ} {v : ∀ i, Fin (k i) → H → ℂ}
    {c : ∀ i, Fin (k i) → (Fin (S.m i) → ℝ) → ℂ} {Φ : S.Families}
    (hΦ : S.Smooth k v c Φ) (g : H) : Ebar (A g Φ) = R g (Ebar Φ) := by
  let := S.families_complete
  let T := Ebar.toContinuousLinearMap
  have hc := continuous_canonicalL2RightAction_orbit D.hG (Ebar Φ)
  refine sub_eq_zero.mp (zero_of_averages (D := D) S.iwasawa.isCompact
    (fun y => T (A y Φ) - R y (Ebar Φ)) ((T.continuous.comp (ha Φ)).sub hc) ?_ g)
  intro φ hφ
  have hi : Integrable (fun y => φ y • A y Φ) dh :=
    (hφ.1.smul (ha Φ)).integrable_of_hasCompactSupport (hφ.2.1.smul_right (f' := fun y => A y Φ))
  have hj : Integrable (fun y => φ y • (R y (Ebar Φ) : L)) dh :=
    (hφ.1.smul hc).integrable_of_hasCompactSupport (hφ.2.1.smul_right (f' := fun y => R y (Ebar Φ)))
  have hv := S.average_represents (ρ := ρ) (A := A) hr ha hf hΦ hφ
  have he := S.convolution_comparison (Ebar := Ebar) hN (@IsTransform.packet F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar hE)
    hΦ hφ _ hv
  simp only [smul_sub, ← T.map_smul]
  exact (integral_sub (T.integrable_comp hi) hj).trans
    (sub_eq_zero.mpr ((T.integral_comp_comm hi).trans he))

omit afG lfG in
private theorem trivial_group {N : ℕ} (hN : N = 0) (r : MatrixRepresentation G (Fin N))
    (hr : IsClosedSubgroup r) : Subsingleton H := by
  subst N
  exact subsingleton_adelicGroupPoints_of_rank_zero r hr

private theorem translate_trivial {B C J : Type} [AddCommGroup B] [AddCommGroup C]
    [Module ℂ B] [Module ℂ C] [Group J] [Subsingleton J]
    (U : Representation ℂ J B) (V : Representation ℂ J C) (E : B → C) (g : J) (v : B) :
    E (U g v) = V g (E v) := by
  rw [Subsingleton.elim g 1, map_one, map_one]
  rfl

theorem translate_all (hE : S.IsTransform Ebar) (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (hn : ∀ y Φ, ‖A y Φ‖ = ‖Φ‖) (ha : ∀ Φ, Continuous fun y => A y Φ)
    (hf : ∀ y (Φ : S.Families) i, ∀ᵐ x ∂spectralMeasure (S.m i),
      (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x))
    (g : H) (Φ : S.Families) : Ebar (A g Φ) = R g (Ebar Φ) := by
  by_cases hn0 : D.N = 0
  · have : Subsingleton H := trivial_group (G := G) (N := D.N) hn0 D.rho D.hrho
    exact translate_trivial A R Ebar g Φ
  have hN := Nat.pos_of_ne_zero hn0
  let U : S.Families →ₗᵢ[ℂ] S.Families := ⟨A g, hn g⟩
  let V : L →ₗᵢ[ℂ] L := ⟨R g, norm_canonicalL2RightAction D.hG g⟩
  suffices he : Ebar.toContinuousLinearMap.comp U.toContinuousLinearMap =
      V.toContinuousLinearMap.comp Ebar.toContinuousLinearMap from
    congrArg (fun T : S.Families →L[ℂ] L => T Φ) he
  let den := @IsTransform.dense
  have hd := @den F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar hE
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.mpr hd) ?_
  intro Ψ hΨ
  let transPacket := @translate_packet
  have htrans := @transPacket F fF nfF G afG agG lfG D I fiI M maM mlM X S ρ A Ebar hN hE hr ha hf
  exact @htrans hΨ.choose hΨ.choose_spec.choose hΨ.choose_spec.choose_spec.choose Ψ
    hΨ.choose_spec.choose_spec.choose_spec g

private theorem equivariant (hE : S.IsTransform Ebar) (hr : ∀ i, IsImaginaryInducedAction (X i) (ρ i))
    (h : (∀ y Φ, ‖A y Φ‖ = ‖Φ‖) ∧ (∀ Φ, Continuous fun y => A y Φ) ∧
      ∀ y Φ i, ∀ᵐ x ∂spectralMeasure (S.m i), (A y Φ).val i x = ρ i (S.er i x) y (Φ.val i x)) :
    S.IsEquivariant Ebar ρ A := by
  let := S.families_complete
  let tr := @translate_all
  have tr0 := @tr F fF nfF G afG agG lfG D I fiI M maM mlM X S ρ A Ebar
  have ht := tr0 hE hr h.1 h.2.1 h.2.2
  let mk := @IsEquivariant.mk
  have hr0 := @mk F fF nfF G afG agG lfG D I fiI M maM mlM X S Ebar ρ A h.1 h.2.1 h.2.2 ht (fun _ hf Φ =>
    Langlands.Analysis.integral_smul_isometric_orbit Ebar (h.2.1 Φ)
      (fun y => h.1 y Φ) (fun y => ht y Φ) hf)
  exact hr0

end RelativeSpectralData

/-- The relative transform intertwines right translation and its strong Haar integrals. -/
theorem relativeSpectralEquivariance : RelativeSpectralEquivarianceStatement := by
  intro F fF nfF G afG agG lfG D I fiI M maM mlM X S
  refine ⟨S.exists_transform, ?_, ?_⟩
  · choose ρ hr using fun i => (imaginaryInducedAction (X i)).1
    exact ⟨ρ, hr⟩
  · intro Ebar hE ρ hr
    have h := S.family_action (ρ := ρ) hr
    let A : Representation ℂ (AdelicGroupPoints F G) S.Families := h.choose
    let eqv := @RelativeSpectralData.equivariant
    have eqv0 := @eqv F fF nfF G afG agG lfG D I fiI M maM mlM X S ρ A Ebar
    have ht := eqv0 hE hr h.choose_spec
    exact ⟨A, ht⟩

end Langlands.Global
