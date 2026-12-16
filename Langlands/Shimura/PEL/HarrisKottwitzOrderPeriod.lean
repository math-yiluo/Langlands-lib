import Langlands.Shimura.PEL.HarrisKottwitzTupleRank
import Langlands.Shimura.PEL.HarrisKottwitzCornerDeterminantProof
import Langlands.Shimura.PEL.HarrisKottwitzFieldLieConverseProof

/-! # Deriving the Lie determinant from integral period coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof
open scoped TensorProduct
open scoped Matrix
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option maxRecDepth 5000
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
attribute [local instance] invF invF' periodFraction periodDVR
open VirtualDatum
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing
open scoped TensorProduct Langlands.PrimeLocalIntegers KottwitzUnramified.PadicCharts
open Global.AdelicFunctoriality KottwitzDual KottwitzLocal KottwitzUnramified KottwitzUnramified.PadicCharts
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalDatum
variable {E K A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {L₀ : Type} [Field L₀] [NumberField L₀] [IsCMField L₀]
  [Algebra.IsQuadraticExtension ℚ L₀] [Algebra L₀ K] {τ₀ : L₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L₀ K) τ₀)}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p}
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
variable {X : AbelianScheme (Spec (CommRingCat.of k))}
  {α : Dat.order →ₐ[PrimeLocalIntegers p] EndP p X}
  {Δ : VirtualDieudonne p k}
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "M" => Δ.realization.obj (X.pDivisibleGroup p)
local notation "S" => Module.Dual L (M).RationalSpace
local notation "F" => crystalF M
open HarrisKottwitzPrimeLocalTuple
variable {m : ℕ} {U : FrobeniusExtension.{0} p m}
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
local notation "σ" => WittVector.FractionRing.frobenius p k
variable [Algebra U.field.Carrier (FractionRing (WittVector p k))]
local notation "V" => (J ⊗[ℚ] A)
local notation "Λ" => periodReference U Dat
variable {u : End0 X}
    {hJ : ∀ a : U.field.Carrier, (WittVector.FractionRing.frobenius p k)^[m]
      (algebraMap U.field.Carrier (FractionRing (WittVector p k)) a) =
        algebraMap U.field.Carrier (FractionRing (WittVector p k)) a}

section
variable (Dat X Δ α U)
/-- The integral period comparison needed to recover the determinant condition
before assembling a polarized tuple. -/
structure OrderPeriod (u : End0 X)
    (hJ : ∀ a : J, (σ)^[m] (algebraMap J L a) = algebraMap J L a) where
  point : D.rationalInvolution.Points J
  frame : V ≃ₗ[J] fixedDual F (Δ.pull p k X X u.asHom) m hJ
  left : ∀ (z : Dat.order) x (v : (M).X),
    (frame ((1 ⊗ₜ[ℚ] (z : A)) * x)).val (1 ⊗ₜ[W] v) =
      (frame x).val (1 ⊗ₜ[W] (Δ.integralPull (α z).asHom v))
  phi : ∀ x, (frame (virtualPhi U point x)).val = dualF F (frame x).val
  integral : ∀ x, x ∈ periodReference U Dat ↔
    ∀ z : (M).X, (frame x).val (1 ⊗ₜ[W] z) ∈ (algebraMap W L).range

end
variable (B : OrderPeriod Dat X α Δ U u hJ)
variable [Algebra (virtualIntegers U) (FractionRing (WittVector p k))]
  [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))]
  {I : Type} [Fintype I] [DecidableEq I]
  (b : Module.Basis I (WittVector p k) (Δ.realization.obj (X.pDivisibleGroup p)).X)
local notation "π" => Δ.pull p k X X u.asHom
local notation "D₀" => fixedDual F π m hJ
local notation "V₀" => ((K →+* ℂ) → Matrix (Fin n) (Fin n) k)
local notation "T" => Module.Dual k (M).FrobeniusQuotient
private local instance : RingHomSurjective (WittVector.frobeniusEquiv p k).toRingHom :=
  ⟨(WittVector.frobeniusEquiv p k).surjective⟩

local notation "actW" => fun z : Dat.order => Δ.integralPull (α z).asHom

/-- The order action in integral period coordinates on the rational fixed dual. -/
def OrderPeriod.act (z : Dat.order) : Module.End J D₀ :=
  B.frame.conj (LinearMap.mulLeft J (1 ⊗ₜ[ℚ] (z : A)))

omit [Algebra (virtualIntegers U) (FractionRing (WittVector p k))] [IsScalarTower (virtualIntegers U) U.field.Carrier (FractionRing (WittVector p k))] in
theorem OrderPeriod.act_apply (z : Dat.order) (x : D₀) (v : (M).X) :
    (B.act z x).val (1 ⊗ₜ[W] v) = x.val (1 ⊗ₜ[W] (actW) z v) := by
  obtain ⟨y,rfl⟩ := B.frame.surjective x
  change (B.frame ((1 ⊗ₜ[ℚ] (z : A)) * B.frame.symm (B.frame y))).val (1 ⊗ₜ[W] v) = _
  rw [LinearEquiv.symm_apply_apply, B.left]

/-- Compare the tangent module with the image of right multiplication in
reference coordinates. The second spanning reduction allows the Frobenius
on the coefficients to change the residue embedding. -/
def OrderPeriod.rightImage
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) = (π) (b.baseChange L j))
    (hd : Fintype.card I = Module.finrank k V₀)
    (q q' : Λ →+ V₀) (ρ : O →+* k)
    (hq : Submodule.span k (Set.range q) = ⊤) (hq' : Submodule.span k (Set.range q') = ⊤)
    (hs : ∀ (a : O) x, q (a • x) = periodReduction hint a • q x)
    (hs' : ∀ (a : O) x, q' (a • x) = ρ a • q' x)
    (d : V₀) (hm : ∀ x y : Λ, y.val = (p : J) • virtualPhi U B.point x.val → q y = q' x * d)
    (g : Dat.order → V₀) (hg : Submodule.span k (Set.range g) = ⊤)
    (hl : ∀ (z : Dat.order) (x y : Λ), y.val = (1 ⊗ₜ[ℚ] (z : A)) * x.val → q y = g z * q x)
    (t : V₀ →ₐ[k] Module.End k T)
    (ht : ∀ z (x : T) v, t (g z) x ((LinearMap.range (M).F).mkQ v) =
      x ((LinearMap.range (M).F).mkQ ((actW) z v))) : RightImage t d := by
  let N := fixedLattice F π m hJ (b.baseChange L) hb hfix O
  letI : AddCommGroup (↥N) := Submodule.addCommGroup (R := O) («M» := D₀) N
  have hN (x : V) : B.frame x ∈ N ↔ x ∈ Λ := by
    rw [mem_fixedLattice_iff_extend m hJ hfix hint F π b hb, dual_baseChange_iff, B.integral]
  let e : N ≃ₗ[O] Λ := (B.frame.symm.restrictScalars O).ofSubmodules N Λ (by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      rw [← hN]
      change B.frame (B.frame.symm y) ∈ N
      rwa [LinearEquiv.apply_symm_apply]
    · exact fun hx => ⟨B.frame x, (hN x).mpr hx, B.frame.symm_apply_apply x⟩)
  let v := fixedColumn M π m hJ b hb hfix («O» := O)
  have cols (r : O →+* k) (l : Λ →+ V₀) (h : Submodule.span k (Set.range l) = ⊤)
      (s : ∀ (a : O) x, l (a • x) = r a • l x) :
      LatticeColumns r v (l.comp e.toAddMonoidHom) := by
    refine ⟨fun a x => ?_, ?_, hd, fun x => ⟨_, sum_fixedColumn M π m hJ b hb hfix x⟩⟩
    · change l (e (a • x)) = r a • l (e x)
      rw [map_smul,s]
    · change Submodule.span k (Set.range (l ∘ e)) = ⊤
      rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, h]
  have H := cols (periodReduction hint) q hq hs
  have H' := cols ρ q' hq' hs'
  have hc : Function.Commute F π := Δ.realization.rationalMap_intertwines
    (virtualTowerMap p k (X := X) (Y := X) u.asHom)
  refine periodRightImage M π m hJ b hb hfix hint hc _ H d (fun i => q' (e (v i)))
    (H'.span_of_surjective (AddMonoidHom.id N) Function.surjective_id (fun a => ⟨a, fun _ => rfl⟩))
    ?_ g hg ((actW)) B.act B.act_apply ?_ t ht
  · intro j
    apply hm
    apply B.frame.injective
    change B.frame (B.frame.symm _) = B.frame ((p : J) • virtualPhi U B.point (B.frame.symm _))
    rw [LinearEquiv.apply_symm_apply, map_smul]
    change (p : J) • fixedF F π m hJ hc (v j).val = (p : J) • B.frame (virtualPhi U B.point (B.frame.symm (v j).val))
    apply congrArg (fun z : D₀ => (p : J) • z)
    apply Subtype.ext
    rw [B.phi, LinearEquiv.apply_symm_apply]
    rfl
  · intro z j
    apply hl
    change B.frame.symm (B.act z _) = (1 ⊗ₜ[ℚ] (z : A)) * B.frame.symm _
    exact B.frame.symm_apply_apply _

open scoped Classical
variable [IsAlgClosed k] [Algebra (PrimeLocalIntegers p) k] [Infinite k]
  (Y : GeometricChart c θ) (r : ResidueField (geometricIntegers p) →+* k)
  (H : Dat.CompletedOrderChart) (hu : IsUnramifiedAt (rationalPrimePlace p) K)
  (f : PrimeLocalRingOfIntegers K p →+* k)
local notation "a₀" => baseScalars (Spec.map (CommRingCat.ofHom f))
local notation "β" => tangentLieAction a₀ X Δ.realization Δ.cotangent α.toRingHom

include hu in
/-- Right multiplication with the prescribed ranks gives the Lie determinant. -/
theorem OrderPeriod.determinant_of_rank
    (hdim : HarrisTaylor.PrescribedRelativeDimension E X n)
    (hfix : ∀ z, (σ)^[m] z = z → ∃ a : J, algebraMap J L a = z)
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range)
    (hb : ∀ j, (M).rationalFrobenius^[m] (b.baseChange L j) = (π) (b.baseChange L j))
    (q q' : Λ →+ V₀) (ρ : O →+* k)
    (hq : Submodule.span k (Set.range q) = ⊤) (hq' : Submodule.span k (Set.range q') = ⊤)
    (hs : ∀ (a : O) x, q (a • x) = periodReduction hint a • q x)
    (hs' : ∀ (a : O) x, q' (a • x) = ρ a • q' x)
    (d : V₀) (hm : ∀ x y : Λ, y.val = (p : J) • virtualPhi U B.point x.val → q y = q' x * d)
    (hl : ∀ (z : Dat.order) (x y : Λ), y.val = (1 ⊗ₜ[ℚ] (z : A)) * x.val →
      q y = orderReduction Y r H z * q x)
    (hf : ∀ x : 𝓞 K, f (algebraMap (𝓞 K) _ x) = r (cmResidueEmbedding θ C.distinguishedEmbedding x))
    (hrank : ∀ s, (d s).rank = C.hodgeFunction s) :
    Dat.DeterminantCondition (Spec.map (CommRingCat.ofHom f)) X α := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt D.rank_gt_one).ne'⟩
  let : Module.Finite k T := Module.Finite.of_injective _ (boundaryCoordinates_injective M b)
  have hd : Fintype.card I = Module.finrank k V₀ := by
    rw [Module.finrank_eq_card_basis (orderReductionBasis Y r H hu),
      ← Module.finrank_eq_card_basis Dat.ratBasis, ← Module.finrank_eq_card_basis b,
      HarrisTaylor.harris_algebra_finrank D]
    exact Δ.realization.finrank_eq_height _ _ (X.pDivisibleGroup_hasHeight p hdim)
  have he : RightImage (splitAction Y r H hu β) d := by
    refine B.rightImage b hfix hint hb hd q q' ρ hq hq' hs hs' d hm (orderReduction Y r H)
      (orderReduction_span Y r H hu) hl _ ?_
    intro z x v
    rw [splitAction_reduction]
    exact tangentLieAction_apply a₀ X Δ.realization Δ.cotangent α.toRingHom z x v
  apply determinantCondition_of_fieldLieActionP_det X Dat f α
  intro z
  rw [← tangentLieAction_det a₀ X Δ.realization Δ.cotangent α.toRingHom]
  have hcorner (s : K →+* ℂ) : Module.finrank k (LinearMap.range
      (splitAction Y r H hu β (splitUnit k s 0 0))) = C.hodgeFunction s :=
    (he.corner s 0).trans (hrank s)
  exact (det_orderReduction_of_corner Y r H hu β C.hodgeFunction (fun _ => 0)
    hcorner Dat.basis z).trans (eval_determinant_reduction Y r H f hf z).symm

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
