import Langlands.Shimura.PEL.HarrisKottwitzMarkingRange
import Langlands.Shimura.PEL.HarrisKottwitzMarkedFixedPoint
import Langlands.Shimura.PEL.HarrisKottwitzVirtualFramePullback

/-! # Twisted conjugacy from paired crystalline frames -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

open Langlands.GroupScheme.Cartier Langlands.GroupScheme.Cartier.FiniteDual
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation KottwitzLocal
open scoped TensorProduct

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

private local instance (M : PadicField.{0} p) : CharZero M.Carrier :=
  Algebra.charZero_of_charZero (Padic p) M.Carrier

variable {U : FrobeniusExtension.{0} p r}
local notation "J" => U.field.Carrier
local notation "V" => J ⊗[ℚ] A
namespace VirtualDatum
variable {k : Type} [Field k] {B : AbelianScheme (Spec (CommRingCat.of k))}
    {Y : DualWitness B} {Δ : VirtualDieudonne p k}

local notation "W" => WittVector p k
local notation "QW" => FractionRing W

open VirtualWitt
namespace PairedFrame

variable [CharP k p] [PerfectRing k p] [IsAlgClosed k]
    {δ : D.rationalInvolution.Points U.field.Carrier} {action : A →ₐ[ℚ] End0 B}
    {π : End0 B} {μ μ' : Hom0 B (Y.dual P)}
    (q : PairedFrame C U Y Δ δ action π μ)
    {δ' : D.rationalInvolution.Points U.field.Carrier}
    (q' : PairedFrame C U Y Δ δ' action π μ')

open Langlands.TraceFormula
local notation "e" => unramified U k
local notation "T" => operators U δ Δ action π
local notation "T'" => operators U δ' Δ action π
local notation "H" => D.harrisHodgePELFormBaseChange C J
local notation "R" => D.rationalInvolution
local notation "θ" => (R).pointsMap (U.frobenius.restrictScalars ℚ).toAlgHom

/-- Change of coordinates through the common solution space of the period equation. -/
def periodTransition (hi : q.ι = (e).embedding) (hi' : q'.ι = (e).embedding) :
    {a : V ≃ₗ[J] V // ∀ x, q'.η (a x) = q.η x} := by
  let := (e).embedding.toAlgebra
  have hf (a : QW) (ha : (T).σ^[r] a = a) : a ∈ (algebraMap J QW).range :=
    ((e).periodic a).mpr ha
  let f := q.spanningFrame hi
  let g := q'.spanningFrame hi'
  have hr : LinearMap.range f.η.val = LinearMap.range g.η.val := by
    ext z
    rw [f.mem_range hf, g.mem_range hf]
    rfl
  let b := LinearEquiv.ofInjective g.η.val g.injective
  let d := (LinearEquiv.ofInjective f.η.val f.injective).trans (LinearEquiv.ofEq _ _ hr)
  exact ⟨d.trans b.symm, fun x => congrArg Subtype.val (b.apply_symm_apply (d x))⟩

/-- The transition is right multiplication by a unit intertwining the twisted operators. -/
theorem exists_transition_intertwiner (hi : q.ι = (e).embedding) (hi' : q'.ι = (e).embedding) :
    ∃ u : (V)ˣ, (∀ x, q'.η (x * u.val) = q.η x) ∧
      ∀ x, virtualPhi U δ' (x * u.val) = virtualPhi U δ x * u.val := by
  let := (e).embedding.toAlgebra
  let f := q.spanningFrame hi
  let g := q'.spanningFrame hi'
  let a := (q.periodTransition q' hi hi').val
  have ha (x : V) : g.η.val (a x) = f.η.val x := (q.periodTransition q' hi hi').property x
  have hl (w : A) (x : V) : a ((1 ⊗ₜ[ℚ] w) * x) = (1 ⊗ₜ[ℚ] w) * a x := by
    apply g.injective
    apply LinearMap.ext
    intro z
    change g.η.val (a ((T).left w x)) z = g.η.val ((T').left w (a x)) z
    rw [ha, f.η.property.1, g.η.property.1, ha]
    rfl
  obtain ⟨u, hu⟩ := VirtualForms.exists_right_unit a hl
  refine ⟨u, fun x => ?_, fun x => ?_⟩
  · rw [← hu]
    exact ha x
  · rw [← hu, ← hu]
    apply g.injective
    apply LinearMap.ext
    intro z
    obtain ⟨z, rfl⟩ := (T).ontoF z
    change g.η.val ((T').Φ (a x)) ((T').F z) = g.η.val (a ((T).Φ x)) ((T).F z)
    rw [ha, g.frobenius, f.frobenius, ha]
    rfl

omit [IsScalarTower E K A] in
private theorem twisted_of_phi (u : (R).Points J)
    (hf : ∀ x : V, virtualPhi U δ' (x * u.val.1.val) = virtualPhi U δ x * u.val.1.val) :
    IsTwistedConjugate ⊤ (θ) δ δ' := by
  have h := hf 1
  simp only [virtualPhi, map_one, one_mul] at h
  have hu : (θ) u * δ'⁻¹ = δ⁻¹ * u :=
    MarkedFixedPoint.point_ext (D := D) h
  refine ⟨u, Subgroup.mem_top _, ?_⟩
  calc
    _ = u⁻¹ * δ * ((θ) u * δ'⁻¹) * δ' := by group
    _ = _ := by rw [hu]; group

omit [PerfectRing k p] [IsAlgClosed k] in
private theorem exists_point_of_scale (u : Vˣ) (ι : J →+* QW) (c : QW) (hc : c ≠ 0)
    (h : ∀ x y : V, ι ((H) (x * u.val) (y * u.val)) = c * ι ((H) x y)) :
    ∃ w : (R).Points J, w.val.1 = u := by
  let := D.simple
  obtain ⟨z, hz⟩ : ∃ z : V, (H) 1 z ≠ 0 := by
    by_contra! hh
    exact one_ne_zero ((D.harrisHodgePELFormBaseChange_nondegenerate C J).1 _ hh)
  let t := (H) (1 * u.val) (z * u.val) / (H) 1 z
  have ht : ι t = c := by
    unfold t
    rw [map_div₀, h, mul_div_cancel_right₀ _ ((map_ne_zero ι).mpr hz)]
  have ht0 : t ≠ 0 := by
    intro he
    exact hc (by rw [← ht, he, map_zero])
  have hp (y : V) : (H) u.val (y * u.val) = t * (H) 1 y := by
    apply ι.injective
    rw [map_mul ι, ht, ← h, one_mul]
  refine ⟨⟨(u, Units.mk0 t ht0), (((R).baseChange J).mem_similitudes_iff _).mpr ?_⟩, rfl⟩
  change u.val * (R).baseChange J u.val = algebraMap J V t
  apply sub_eq_zero.mp
  apply (D.harrisHodgePELFormBaseChange_nondegenerate C J).1
  intro y
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, D.harrisHodgePELFormBaseChange_right,
    AlgebraInvolution.apply_apply, hp, Algebra.algebraMap_eq_smul_one, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- A rational rescaling of the pairing leaves the twisted conjugacy class
unchanged when both frames use the unramified embedding. -/
theorem twisted_of_scale (hi : q.ι = (e).embedding) (hi' : q'.ι = (e).embedding)
    (s : ℚˣ) (hs : μ = (s : ℚ) • μ') : IsTwistedConjugate ⊤ (θ) δ δ' := by
  subst μ
  obtain ⟨u, hu, hf⟩ := q.exists_transition_intertwiner q' hi hi'
  let : CharZero QW := charZero_of_injective_ringHom q.ι.injective
  let a : QW := (s.val : QW) * q'.scale.val
  have ha : a ≠ 0 := mul_ne_zero (Rat.cast_ne_zero.mpr s.ne_zero) q'.scale.ne_zero
  let c := a⁻¹ * q.scale.val
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero ha) q.scale.ne_zero
  have hp (x y : V) : q.ι ((H) (x * u.val) (y * u.val)) = c * q.ι ((H) x y) := by
    have hq : framePairing (Δ := Δ) (weilTowerIso P Y Δ) ((s : ℚ) • μ') (q.η x) (q.η y) =
        q.scale.val * q.ι ((H) x y) := q.pairing x y
    have hq' : framePairing (Δ := Δ) (weilTowerIso P Y Δ) μ'
        (q'.η (x * u.val)) (q'.η (y * u.val)) =
        q'.scale.val * q'.ι ((H) (x * u.val) (y * u.val)) := q'.pairing _ _
    rw [hu, hu, hi', ← hi] at hq'
    rw [framePairing_smul, hq', ← mul_assoc] at hq
    unfold c
    rw [mul_assoc]
    apply mul_left_cancel₀ ha
    rw [← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    exact hq
  obtain ⟨w, hw⟩ := exists_point_of_scale (C := C) (U := U) (k := k) u q.ι c hc hp
  apply twisted_of_phi (δ := δ) (δ' := δ') w
  rw [hw]
  exact hf

local notation "normCond" => fun t : KottwitzTriple D p U.field.Carrier =>
  t.HasMatchingNorm (U.frobenius.restrictScalars ℚ) r (U.embedding.restrictScalars ℚ)

/-- The two triples can use different embeddings of the coefficient field.
Rotate each frame to the same one before taking the transition map. -/
theorem twisted_of_matching {t t' : KottwitzTriple D p U.field.Carrier}
    (h : (normCond) t) (h' : (normCond) t')
    (f : PairedFrame C U Y Δ t.delta action π μ)
    (g : PairedFrame C U Y Δ t'.delta action π μ')
    (s : ℚˣ) (hs : μ = (s : ℚ) • μ') : IsTwistedConjugate ⊤ (θ) t.delta t'.delta := by
  obtain ⟨f₀, hf⟩ := f.exists_embedding (t := t) h (e).embedding (e).scalars
  obtain ⟨g₀, hg⟩ := g.exists_embedding (t := t') h' (e).embedding (e).scalars
  exact f₀.twisted_of_scale g₀ hf hg s hs

end PairedFrame
end VirtualDatum
end Langlands.Shimura.PEL.KottwitzPointCount
