import Langlands.Stabilization.Local.WeightedPadic.PrimitiveReduction
import Langlands.Stabilization.Local.WeightedPadic.PrimitiveLevi
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding
import Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof

/-! # Recognizing a full induction from a smaller measured Levi -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.Generation.Support
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarishChandraSchwartz
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X Y : SourceSpace F}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open private TemperedInduction.half_eq TemperedInduction.covariance from
  Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding
open private Diagonal.normalize from
  Langlands.Stabilization.Local.WeightedPadic.InductionGenerationSpan

/-- Ordinary normalized induction on the actual point groups of a source Levi. -/
abbrev induce (L : SourceLevi X Y) :=
  leviInductionFunctor.{0,u} L.L.incl L.L.levi L.L.radical L.L.parabolic L.L.unipotent
    L.L.rational L.L.decomposition

section Sections
variable {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (L : SourceLevi X Y) (d : Weighted.HeightImage Y.α ≃+ Λ) (δ : TemperedOmega.{u} Y)

local notation "D₀" => isSemidirectDecomposition_pointImage L.L.incl L.L.levi L.L.radical
    L.L.parabolic.isClosedSubgroup L.L.unipotent L.L.decomposition
local notation "C₀" => isClosed_pointImage_comp L.L.incl L.L.radical
    L.L.parabolic.isClosedSubgroup (IsUnipotentRadical.isClosedSubgroup (And.left L.L.unipotent))
local notation "E₀" => leviPointsEquiv L.L.incl L.L.levi L.L.parabolic L.L.rational
local notation "A₀" => inducingRepresentation D₀ C₀ (SmoothRep.pullback (ContinuousMulEquiv.symm E₀) (TemperedOmega.π δ))

private theorem section_covariance (f : rationalPoints X.G → δ.π)
    (h : ∀ (q : pointImage L.L.incl) x, f (q.val * x) = (A₀) q (f x)) :
    ∀ m (a : L.L.chart.U) x,
      f (L.L.chart.i m * a.val * x) = inducingFactor L d 0 m • δ.π.representation m (f x) := by
    intro m a x
    let b := (E₀) m
    have hm : b.val = L.L.chart.i m := (L.L.points m).symm
    let u : pointImage (L.L.radical ≫ L.L.incl) := ⟨a.val, by
      change a.val ∈ (rationalPoints.map (L.L.radical ≫ L.L.incl)).range
      rw [← L.L.range]
      exact a.property⟩
    let q : pointImage L.L.incl := ⟨b.val, (D₀).levi_le b.property⟩ *
      ⟨u.val,(D₀).unipotent_le u.property⟩
    have hq : q.val = L.L.chart.i m * a.val := congrArg (· * a.val) hm
    rw [← hq,h]
    change (HaarModulus.closedHalfCharacter _ C₀ _ (D₀).le_normalizer q : ℂ) •
      δ.π.representation ((E₀).symm ((D₀).projection q)) (f x) = _
    rw [closedHalfCharacter_eq_comp_projection D₀ C₀
      (isUnimodularModulus_pointImage_radical L.L.incl L.L.radical
        L.L.parabolic.isClosedSubgroup L.L.unipotent.1), MonoidHom.comp_apply,
      show (D₀).projection q = b from (D₀).projection_mul b u,
      TemperedInduction.half_eq L d _ L.L.range (C₀) _ (D₀).levi_le_normalizer b m hm,
      show (E₀).symm b = m from (E₀).symm_apply_apply m]

private def evaluate : ((induce L).obj δ.π) →ₗ[ℂ] sections L d δ 0 where
  toFun f := ⟨f.val.val, Langlands.Induction.eval_isLocallyConstant _ (A₀) f,
    section_covariance L d δ f.val.val f.val.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (R : ∀ s, sections L d δ 0 ≃ₗ[ℂ] sections L d δ s)
    (I : InducedAction Λ (rationalPoints X.G) (sections L d δ 0))

private theorem evaluate_bijective (hI : Induces L d δ R I) :
    Function.Bijective (evaluate L d δ) := by
  refine ⟨fun f g h => Subtype.ext (Subtype.ext (congrArg (fun z : sections L d δ 0 => z.val) h)),?_⟩
  intro f
  obtain ⟨v,rfl⟩ := (R 0).surjective f
  have hcov : ∀ q : pointImage L.L.incl, ∀ x, (R 0 v).val (q.val * x) =
      (A₀) q ((R 0 v).val x) :=
    TemperedInduction.covariance L d δ 0 δ (LinearEquiv.refl ℂ _)
      (by intro m w; rw [TemperedInduction.phase_zero,one_smul]; rfl) (R 0 v)
  refine ⟨⟨⟨(R 0 v).val,hcov⟩,?_⟩,rfl⟩
  obtain ⟨K,hK⟩ := (I.admissible 0).1 v
  refine ⟨K,fun k => Subtype.ext (funext fun x => ?_)⟩
  change (R 0 v).val (x * k.val) = (R 0 v).val x
  rw [← hI.1, show I.ρ 0 k.val v = v from hK k]

/-- The ordinary action at zero is the entire normalized smooth induction. -/
def sectionEquiv (hI : Induces L d δ R I) :
    ((induce L).obj δ.π).representation.Equiv (I.ρ 0) := by
  let e := LinearEquiv.ofBijective (evaluate L d δ) (evaluate_bijective L d δ R I hI)
  refine Representation.Equiv.mk (e.trans (R 0).symm) ?_
  intro g
  apply LinearMap.ext
  intro f
  change (R 0).symm (e (((induce L).obj δ.π).representation g f)) =
    I.ρ 0 g ((R 0).symm (e f))
  apply (R 0).injective
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  funext x
  rw [hI.1, LinearEquiv.apply_symm_apply]
  rfl

end Sections

variable [CharZero F]

private theorem series (hX : AdmissibleCharacter X) (L : SourceLevi X Y)
    (hY : AdmissibleCharacter Y) (hd : Lie.dimension Y.G < Lie.dimension X.G)
    (δ : TemperedOmega.{u} Y) (hi : δ.π.IsIrreducible) (τ : TemperedOmega.{u} X)
    (ht : τ.π.IsIrreducible) (e : τ.π.representation.Equiv ((induce L).obj δ.π).representation) :
    ¬ Primitive τ := by
  obtain ⟨full,⟨d⟩⟩ := (hasLatticeCoordinates Y).2.2
  have h := twistedInduction.{u,0,0} L d δ hX full
  obtain ⟨R,hR,_⟩ := h.1
  obtain ⟨I,hI,_⟩ := (h.2 R hR).1
  let n := Module.finrank ℤ (Weighted.HeightImage Y.α)
  let C : Chart X := {
    N := Y, character := hY, Q := L, space := Fin n → ℝ,
    lattice := Weighted.heightLattice n, full := full, d := d }
  let S : Series.{u} C := ⟨δ,hi,I,R,hR,hI⟩
  let f := e.trans (sectionEquiv L d δ R I hI)
  have hi' := (h.2 R hR).2 I hI
  let B := LinearEquiv.ofBijective (I.origin 0) (hi'.1 0)
  obtain ⟨c,hc⟩ := origin_scalar τ ht _ f B (hi'.2.1 0)
  exact fun hp => hp.2 ⟨C,S,hd,f,c,hc⟩

/-- An ordinary full induction whose irreducible inducing representation is
unitarizable, tempered in the exponent sense and stable with the required twist. -/
def FullInduction (τ : TemperedOmega.{u} X) (L : SourceLevi X Y) : Prop :=
  ∃ ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G), ρ.IsIrreducible ∧
    IsNormalizedExponentTempered Y.D.reductive ρ ∧ IsUnitarizable ρ.representation ∧
    Nonempty (τ.π.representation.Equiv ((induce L).obj ρ).representation) ∧
    ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ g v, ρ.representation (rationalPoints.mapEquiv Y.α g) (T v) =
      (Y.D.ω g : ℂ) • T (ρ.representation g v)

omit [CharZero F] in
private theorem admissible_character (hX : AdmissibleCharacter X) (L : SourceLevi X Y)
    (ρ : SmoothRep.{0,0,u} ℂ (rationalPoints Y.G)) (hi : ρ.IsIrreducible) (ha : ρ.IsAdmissible)
    (T : ρ ≃ₗ[ℂ] ρ) (hT : ∀ g v, ρ.representation (rationalPoints.mapEquiv Y.α g) (T v) =
      (Y.D.ω g : ℂ) • T (ρ.representation g v)) : AdmissibleCharacter Y := by
  refine ⟨fun g => ?_,?_⟩
  · rw [L.measures.character]; exact hX.1 _
  intro z hz he
  obtain ⟨χ,⟨_,hχ⟩,_⟩ := admissibleSchur_centralCharacter ρ.representation ha hi
  have : Nontrivial ρ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints Y.G))
    ρ.representation.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : ρ)
  have hv' : T (ρ.representation z v) ≠ 0 := by
    rw [hχ ⟨z,hz⟩, map_smul]
    exact smul_ne_zero (χ _).ne_zero (fun h => hv (T.injective (h.trans (map_zero T).symm)))
  have h := hT z v
  rw [he, hχ ⟨z,hz⟩ (T v), ← map_smul, ← hχ ⟨z,hz⟩ v] at h
  exact Units.ext (smul_left_injective ℂ hv' (h.symm.trans (one_smul ℂ _).symm))

/-- The twisting operator can be normalized to preserve a positive form, and
the full ordinary induction then supplies a presentation excluded by primitivity. -/
theorem FullInduction.not_primitive (hc : NormalizedExponentAnalyticTemperedStatement.{u})
    (hX : AdmissibleCharacter X) {τ : TemperedOmega.{u} X} (ht : τ.π.IsIrreducible)
    {L : SourceLevi X Y} (hd : Lie.dimension Y.G < Lie.dimension X.G)
    (h : FullInduction τ L) : ¬ Primitive τ := by
  obtain ⟨ρ,hi,he,⟨b⟩,⟨e⟩,T,hT⟩ := h
  have ha : ρ.IsAdmissible := he.1
  have hY := admissible_character hX L ρ hi ha T hT
  obtain ⟨c,hc'⟩ := Diagonal.normalize ha hi b (rationalPoints.mapEquiv Y.α) Y.D.ω hY.1 T hT
  have hl := SmoothRep.hasFiniteLength_of_isIrreducible hi
  let δ : TemperedOmega.{u} Y := {
    π := ρ, admissible := ha, length := hl, A := c • T
    intertwines := by
      intro g v
      rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, map_smul, hT, smul_comm]
    unitary := ⟨b,hc'⟩
    tempered := (hc F Y.G Y.D.reductive ρ ha hl ⟨b⟩).mp he }
  exact series hX L hY hd δ hi τ ht e

/-- Remaining ordinary induction criterion for level finiteness. -/
theorem primitiveFiniteness_of_full_induction (hc : NormalizedExponentAnalyticTemperedStatement.{u})
    (hf : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
      [IsNonarchimedeanLocalField k] [CharZero k] {M N : SourceSpace k},
      AdmissibleCharacter M → ∀ (τ : TemperedOmega.{u} M), τ.π.IsIrreducible →
      ∀ (P : ParabolicDatum M.G) (σ : SmoothRep.{0,0,u} ℂ (rationalPoints P.M)),
        Discrete σ → Occurs τ P σ → ∀ L : SourceLevi M N, Confines M P σ L →
          FullInduction τ L) : PrimitiveFiniteness.{u} := by
  apply primitiveFiniteness_of_rigidity hc
  intro k _ _ _ _ _ M hM τ ht P σ hs ho
  by_contra hr
  obtain ⟨N,L,hd,hL⟩ := smaller_levi M hM τ ht.1 P σ hs ho hr
  exact FullInduction.not_primitive hc hM ht.1 hd (hf hM τ ht.1 P σ hs ho L hL) ht

end Langlands.Stabilization.Local.WeightedPadic.Generation.Support
