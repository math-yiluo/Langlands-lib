import Langlands.Representation.Archimedean.ContinuousCoinducedCompactFinite
import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Shimura.PEL.HarrisCompactInducedTrace
import Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact

/-! # The finite vectors of Harris compact-picture realizations -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000

noncomputable section

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution NumberField ContRepresentation
open Langlands.Archimedean Langlands.FiniteVectors

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalInvolution.Points ℝ
local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "K∞" => D.archimedeanCentralizer C
local notation "Kc" => harrisNormOneCompact D C
local notation "K₀" => harrisCompactFactor D C

private def normOneCompactToFactor : Kc ≃* K₀ where
  toFun k := ⟨k.val.val, k.property, multiplier_eq_one_of_mem D C k.val.val k.property k.val.property⟩
  invFun k := ⟨⟨k.val, by
    change (multiplier σ k.val) ^ 2 = 1
    rw [show multiplier σ k.val = 1 from k.property.2, one_pow]⟩, k.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private abbrev normOneCompactAction (T : RealRepresentation.{u,v,w,h} D C) :
    Representation ℂ Kc T.Space :=
  T.linearAction.comp ((normOne σ).subtype.comp (Kc).subtype)

private theorem isFiniteVector_normOneCompact_iff (T : RealRepresentation.{u,v,w,h} D C)
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ T.linearAction χ) (x : T.Space) :
    IsFiniteVector (normOneCompactAction D C T) x ↔ x ∈ T.finitePart.toSubmodule := by
  rw [← isFiniteVector_harrisCompactFactor_iff T hχ]
  have heq : orbitSpan (normOneCompactAction D C T) x =
      orbitSpan (normCompactRepresentation K₀ T.action) x := by
    unfold orbitSpan
    congr 1
    exact (normOneCompactToFactor D C).surjective.range_comp fun k : K₀ => T.action k.val x
  unfold IsFiniteVector
  rw [heq]

private abbrev normOneCompactSumAction {m : ℕ}
    (Q : Fin m → RealRepresentation.{u,v,w,h} D C) :=
  (normOneHilbertSumAction D C Q).comp (Kc).subtype

section HilbertSum

variable {m : ℕ} (Q : Fin m → RealRepresentation.{u,v,w,h} D C)

local notation "SumFiber" => (fun i => (Q i).Space)
local notation "H" => PiLp 2 SumFiber
local notation "β" => linearRepresentation (normOneCompactSumAction D C Q)
local notation "Hfin" => (FiniteVectors.subrepresentation β).toSubmodule

private theorem isContinuousRepresentation_normOneCompactSumAction :
    IsContinuousRepresentation (normOneCompactSumAction D C Q) := by
  apply (PiLp.continuous_toLp 2 SumFiber).comp
  refine continuous_pi fun i => ?_
  change Continuous (fun p : Kc × H => (Q i).action p.1.val.val (p.2 i))
  exact (Q i).continuous_action.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((PiLp.continuous_apply 2 SumFiber i).comp continuous_snd))

private def normOneCompactSumProjection (i : Fin m) :
    (β).IntertwiningMap (normOneCompactAction D C (Q i)) :=
  ⟨(PiLp.proj 2 SumFiber i).toLinearMap, fun _ => LinearMap.ext fun _ => rfl⟩

private def normOneCompactSumToPi :
    (β).IntertwiningMap
      (HarishChandraPair.piRepresentation fun i => normOneCompactAction D C (Q i)) :=
  ⟨(WithLp.linearEquiv 2 ℂ (∀ i, (Q i).Space)).toLinearMap, fun _ => LinearMap.ext fun _ => rfl⟩

variable {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
  (hχ : ∀ i, HasCentralCharacter D.rationalInvolution (Q i).linearAction χ)

include hχ in
private theorem isFiniteVector_normOneCompactSum_iff (x : H) :
    IsFiniteVector β x ↔ ∀ i, x i ∈ (Q i).finitePart.toSubmodule := by
  constructor
  · intro hx i
    exact (isFiniteVector_normOneCompact_iff D C (Q i) (hχ i) (x i)).mp
      (hx.map (normOneCompactSumProjection D C Q i))
  · intro hx
    apply (isFiniteVector_map_iff (normOneCompactSumToPi D C Q)
      (WithLp.linearEquiv 2 ℂ (∀ i, (Q i).Space)).injective x).mp
    exact HarishChandraPair.isFiniteVector_pi _
      (fun i => (isFiniteVector_normOneCompact_iff D C (Q i) (hχ i) (x i)).mpr (hx i))

private def hilbertSumFiniteEquiv : Hfin ≃ₗ[ℂ] (∀ i, (Q i).finitePart.toSubmodule) where
  toFun x i := ⟨x.val i, (isFiniteVector_normOneCompactSum_iff D C Q hχ x.val).mp x.property i⟩
  invFun x := ⟨WithLp.toLp 2 (fun i => (x i).val),
    (isFiniteVector_normOneCompactSum_iff D C Q hχ _).mpr (fun i => (x i).property)⟩
  left_inv _ := Subtype.ext (PiLp.ext fun _ => rfl)
  right_inv _ := funext fun _ => Subtype.ext rfl
  map_add' _ _ := funext fun _ => Subtype.ext rfl
  map_smul' _ _ := funext fun _ => Subtype.ext rfl

private def normalizedCompact (k : K∞) : Kc :=
  ⟨normalized σ k.val, (normalized_mem_harrisCompactFactor D C k).1⟩

private def centralFactor (k : K∞) : Subgroup.center G := scalarCentral σ (scale σ k.val)

private theorem compactAction_hilbertSumFiniteEquiv (k : K∞) (x : Hfin) :
    (fun i => (Q i).compactAction k (hilbertSumFiniteEquiv D C Q hχ x i)) =
      hilbertSumFiniteEquiv D C Q hχ
        ((χ (centralFactor D C k) : ℂ) •
          FiniteVectors.representation β (normalizedCompact D C k) x) := by
  funext i
  apply Subtype.ext
  change (Q i).action k.val (x.val i) =
    (χ (centralFactor D C k) : ℂ) • (Q i).action (normalized σ k.val).val (x.val i)
  have he := scalarPoint_mul_normalized σ k.val
  calc
    _ = (Q i).action (scalarPoint σ (scale σ k.val) * (normalized σ k.val).val) (x.val i) :=
      congrArg (fun g : G => (Q i).action g (x.val i)) he.symm
    _ = _ := by
      rw [_root_.map_mul]
      exact hχ i (centralFactor D C k) _

include hχ in
private theorem harrisCompactFamilyEquivalent_of_sumEquiv {l : ℕ}
    (R : Fin l → RealRepresentation.{u,v,w,h} D C)
    (hχR : ∀ i, HasCentralCharacter σ (R i).linearAction χ)
    (e : (FiniteVectors.representation β).Equiv
      (FiniteVectors.representation (linearRepresentation (normOneCompactSumAction D C R)))) :
    HarrisCompactFamilyEquivalent D C Q R := by
  let eQ := hilbertSumFiniteEquiv D C Q hχ
  let eR := hilbertSumFiniteEquiv D C R hχR
  refine ⟨(eQ.symm.trans e.toLinearEquiv).trans eR, ?_⟩
  intro k v
  let x := eQ.symm v
  have hv : eQ x = v := eQ.apply_symm_apply v
  rw [← hv]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change eR (e.toIntertwiningMap (eQ.symm (fun i => (Q i).compactAction k (eQ x i)))) =
    fun j => (R j).compactAction k (eR (e x) j)
  dsimp only [eQ, eR]
  rw [compactAction_hilbertSumFiniteEquiv D C Q hχ k x,
    compactAction_hilbertSumFiniteEquiv D C R hχR k (e x)]
  simp only [LinearEquiv.symm_apply_apply, map_smul, e.toIntertwiningMap.isIntertwining]
  rfl

end HilbertSum

section CompactPicture

attribute [local instance] AlgebraInvolution.points_t2Space

variable [Module.Finite ℚ A] {V : Type*}
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {P : Subgroup (normOne D.rationalInvolution)} {d : ℕ}
  {π : ContRepresentation ℂ P V}
  {τ : ContRepresentation ℂ (P ⊓ harrisNormOneCompact D C :
    Subgroup (normOne D.rationalInvolution)) V}
  (hτ : ∀ k : (P ⊓ harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)),
    τ k = π (Subgroup.inclusion inf_le_left k))
  (hPK : Function.Surjective fun a : P × harrisNormOneCompact D C =>
    (a.1 : normOne D.rationalInvolution) * (a.2 : normOne D.rationalInvolution))
  (logP : P →ₜ* Multiplicative (Fin d → ℝ))
  (hlog : ∀ k : (P ⊓ harrisNormOneCompact D C : Subgroup (normOne D.rationalInvolution)),
    logP (Subgroup.inclusion inf_le_left k) = 1)
  (hP : IsClosed (P : Set (normOne D.rationalInvolution)))
  (hπ : Continuous fun x : P × V => π x.1 x.2)

local notation "compactKc" => isCompact_harrisNormOneCompact D C
local notation "compactActionAt" => coinducedExponentialTwistCompact hτ hPK logP hlog hP compactKc hπ
local notation "Sections" => τ.coindV (subgroupInclusionHom inf_le_right)
local notation "commonAction" => τ.coind (subgroupInclusionHom inf_le_right)

omit [FiniteDimensional ℂ V] in
private theorem compactActionAt_restrict (z : Fin d → ℂ) (k : Kc) (s : Sections) :
    compactActionAt z (k : G₁) s = commonAction k s := by
  apply Subtype.ext
  ext j
  change (compactActionAt z (k : G₁) s).val j = s.val (j * k)
  have he : ((1 : P) : G₁) * ((j * k : Kc) : G₁) = (j : G₁) * (k : G₁) := by simp
  rw [coinducedExponentialTwistCompact_apply_of_mul hτ hPK logP hlog hP compactKc hπ
    z s (k : G₁) j 1 (j * k) he]
  simp

/-- A dense equivariant Hilbert-sum realization identifies the finite vectors
of the compact picture with those of the norm-one compact action on the sum. -/
def compactFiniteEquiv_harrisCompactRealization {m : ℕ} (z : Fin d → ℂ)
    (Q : Fin m → RealRepresentation.{u,v,w,h} D C)
    (J : Sections →L[ℂ] PiLp 2 (fun i => (Q i).Space))
    (hinj : Function.Injective J) (hdense : DenseRange J)
    (hact : ∀ g s, J (compactActionAt z g s) = normOneHilbertSumAction D C Q g (J s)) :
    (FiniteVectors.representation (commonAction).toRepresentation).Equiv
      (FiniteVectors.representation (linearRepresentation (normOneCompactSumAction D C Q))) := by
  let : CompactSpace Kc := isCompact_iff_compactSpace.mp compactKc
  let : MeasurableSpace Kc := borel Kc
  let : BorelSpace Kc := ⟨rfl⟩
  refine compactCoinducedFiniteEquiv τ (subgroupInclusionHom inf_le_right)
    (normOneCompactSumAction D C Q) (isContinuousRepresentation_normOneCompactSumAction D C Q)
    J (fun k s => ?_) hinj hdense
  change J (commonAction k s) = normOneHilbertSumAction D C Q k.val (J s)
  rw [← compactActionAt_restrict D C hτ hPK logP hlog hP hπ z k s]
  exact hact k.val s

/-- Two dense equivariant Hilbert-sum realizations of one compact picture at
different parameters have equivalent Harris centralizer actions on finite
vectors when their constituents share a central character. -/
theorem HarrisCompactFamilyEquivalent.ofCompactRealizations
    {m l : ℕ} (z z' : Fin d → ℂ)
    (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (R : Fin l → RealRepresentation.{u,v,w,h} D C)
    {χ : Subgroup.center G →* ℂˣ}
    (hχQ : ∀ i, HasCentralCharacter σ (Q i).linearAction χ)
    (hχR : ∀ i, HasCentralCharacter σ (R i).linearAction χ)
    (J : Sections →L[ℂ] PiLp 2 (fun i => (Q i).Space))
    (J' : Sections →L[ℂ] PiLp 2 (fun i => (R i).Space))
    (hinj : Function.Injective J) (hinj' : Function.Injective J')
    (hdense : DenseRange J) (hdense' : DenseRange J')
    (hact : ∀ g s, J (compactActionAt z g s) = normOneHilbertSumAction D C Q g (J s))
    (hact' : ∀ g s, J' (compactActionAt z' g s) = normOneHilbertSumAction D C R g (J' s)) :
    HarrisCompactFamilyEquivalent D C Q R :=
  let e := compactFiniteEquiv_harrisCompactRealization D C hτ hPK logP hlog hP hπ z Q
    J hinj hdense hact
  let e' := compactFiniteEquiv_harrisCompactRealization D C hτ hPK logP hlog hP hπ z' R
    J' hinj' hdense' hact'
  harrisCompactFamilyEquivalent_of_sumEquiv D C Q hχQ R hχR (e.symm.trans e')

end CompactPicture

end Langlands.Shimura.KottwitzReal
