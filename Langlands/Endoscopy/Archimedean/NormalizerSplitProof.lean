import Langlands.Endoscopy.Archimedean.NormalizerSplit
import Langlands.Endoscopy.Archimedean.EllipticRestrictionProof
import Langlands.Endoscopy.Archimedean.SplitActionsProof
import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.ExteriorCartanInvolution
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.RealReductive.InnerTypeLieCenterProof
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.ProductExpChart

/-! # Split actions from twisted normalizers -/

noncomputable section
open Langlands.RealReductive Langlands.LinearLieGroup LieAlgebra

namespace Langlands.Endoscopy.Archimedean

universe u v w d k

namespace NormalizerSplit

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {X : Type v} {B : TwistedSpace G X}
  {θ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}

open private Langlands.Endoscopy.Archimedean.SplitAction.map_derived from
  Langlands.Endoscopy.Archimedean.SplitActionsProof
open private Langlands.Endoscopy.Archimedean.SplitAction.central from
  Langlands.Endoscopy.Archimedean.SplitActionsProof

open private Langlands.RealReductive.RealReductiveGroup.lieCartanEquiv from
  Langlands.Representation.RealReductive.ExteriorCartanInvolution

private theorem central_derived {x : R.lieAlgebra} (hz : x ∈ center ℝ R.lieAlgebra)
    (hd : x ∈ derivedSeries ℝ R.lieAlgebra 1) : x = 0 := by
  have h := Langlands.Algebra.isCompl_center_derived_of_radical_eq_center
    R.hasCentralRadical_lieAlgebra.radical_eq_center
  exact Submodule.disjoint_def.mp h.disjoint _ hz hd

private theorem dagger_derived {D : R.lieAlgebra} (hd : D ∈ derivedSeries ℝ R.lieAlgebra 1) :
    R.daggerLie D ∈ derivedSeries ℝ R.lieAlgebra 1 := by
  rw [← neg_mem_iff]
  exact Langlands.Endoscopy.Archimedean.SplitAction.map_derived (Langlands.RealReductive.RealReductiveGroup.lieCartanEquiv R) hd

/-- A normal element and its adjoint have the same real eigenvectors
with the same eigenvalues under the bracket action. -/
private theorem adjoint_eigen {H Y : R.lieAlgebra} (hn : ⁅H, R.daggerLie H⁆ = 0)
    {r : ℝ} (he : ⁅H, Y⁆ = r • Y) : ⁅R.daggerLie H, Y⁆ = r • Y := by
  let Z := ⁅R.daggerLie H, Y⁆ - r • Y
  have he' : ⁅H, Z⁆ = r • Z := by
    unfold Z
    rw [lie_sub, leibniz_lie, hn, zero_lie, zero_add, lie_smul, he, lie_smul, smul_sub]
  have h := R.isPositiveAdjointForm_lieAlgebraDaggerTraceForm
  have hz : R.lieAlgebraDaggerTraceForm Z Z = 0 := by
    change R.lieAlgebraDaggerTraceForm (⁅R.daggerLie H, Y⁆ - r • Y) Z = 0
    rw [map_sub R.lieAlgebraDaggerTraceForm, LinearMap.sub_apply, h.lie, h.invol, he',
      map_smul R.lieAlgebraDaggerTraceForm, LinearMap.smul_apply, map_smul, sub_self]
  apply sub_eq_zero.mp
  by_contra hne
  exact (h.pos Z hne).ne' hz

private theorem central_diff (P : ParabolicPair R) (Y : P.splitPart)
    (φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (hn : ⁅φ (P.splitLieMap Y), R.daggerLie (φ (P.splitLieMap Y))⁆ = 0) :
    R.daggerLie (φ (P.splitLieMap Y)) - φ (P.splitLieMap Y) ∈ center ℝ R.lieAlgebra := by
  let D := R.daggerLie (φ (P.splitLieMap Y)) - φ (P.splitLieMap Y)
  have hall : ∀ x : 𝔸, ∀ hx : x ∈ (⨆ α, P.rootSpace α),
      ⁅D, φ ⟨x, show x ∈ R.lieAlgebra by rw [P.iSup_rootSpace_eq_lieAlgebra] at hx; exact hx⟩⁆ = 0 := by
    intro x hx
    induction hx using Submodule.iSup_induction' with
    | mem α x hx =>
      let y : R.lieAlgebra := ⟨x, (P.mem_rootSpace.mp hx).1⟩
      have he : ⁅φ (P.splitLieMap Y), φ y⁆ = α Y • φ y := by
        rw [← φ.map_lie, show ⁅P.splitLieMap Y, y⁆ = α Y • y from
          Subtype.ext ((P.mem_rootSpace.mp hx).2 Y), map_smul]
      change ⁅D, φ y⁆ = 0
      unfold D
      rw [sub_lie, adjoint_eigen hn he, he, sub_self]
    | zero =>
      change ⁅D, φ 0⁆ = 0
      rw [map_zero, lie_zero]
    | add x y hx hy ih ih' =>
      rw [P.iSup_rootSpace_eq_lieAlgebra] at hx hy
      change ⁅D, φ (⟨x, hx⟩ + ⟨y, hy⟩)⁆ = 0
      rw [map_add, lie_add, ih, ih', add_zero]
  rw [LieModule.mem_maxTrivSubmodule]
  intro x
  obtain ⟨y, rfl⟩ := φ.surjective x
  change ⁅φ y, D⁆ = 0
  rw [← lie_skew, show ⁅D, φ y⁆ = 0 from hall y (by rw [P.iSup_rootSpace_eq_lieAlgebra]; exact y.property),
    neg_zero]

private theorem self_adjoint (P : ParabolicPair R) (Y : P.splitPart)
    (φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra)
    (hs : ∀ Z ∈ R.lieSplitComponent, φ Z ∈ R.lieSplitComponent)
    (hn : ⁅φ (P.splitLieMap Y), R.daggerLie (φ (P.splitLieMap Y))⁆ = 0) :
    R.daggerLie (φ (P.splitLieMap Y)) = φ (P.splitLieMap Y) := by
  obtain ⟨Z, hz, D, hd, he⟩ := R.exists_add_mem_center_mem_derived (P.splitLieMap Y)
  have he' : R.daggerLie Z - Z = D - R.daggerLie D := by
    have h : R.daggerLie (P.splitLieMap Y) = P.splitLieMap Y := Subtype.ext (P.dagger_eq _ Y.property)
    rw [he, map_add] at h
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h, add_comm Z D])
  have hz' : R.daggerLie Z = Z := by
    apply sub_eq_zero.mp
    apply central_derived ((center ℝ R.lieAlgebra).sub_mem _ hz)
    · rw [he']
      exact (derivedSeries ℝ R.lieAlgebra 1).sub_mem hd (dagger_derived hd)
    · rw [← neg_mem_iff]
      exact Langlands.Endoscopy.Archimedean.SplitAction.central (Langlands.RealReductive.RealReductiveGroup.lieCartanEquiv R) _ hz
  have hφ : R.daggerLie (φ Z) = φ Z := Subtype.ext
    (R.mem_pSpace.mp (hs Z ⟨R.mem_pSpace.mpr (congrArg Subtype.val hz'), hz⟩).1)
  apply sub_eq_zero.mp
  apply central_derived (central_diff P Y φ hn)
  rw [he, map_add, map_add, hφ, add_sub_add_left_eq_sub]
  exact (derivedSeries ℝ R.lieAlgebra 1).sub_mem (dagger_derived (Langlands.Endoscopy.Archimedean.SplitAction.map_derived φ hd)) (Langlands.Endoscopy.Archimedean.SplitAction.map_derived φ hd)

private theorem levi_iff (P : ParabolicPair R) (x : R.lieAlgebra) :
    (x : 𝔸) ∈ P.leviLie ↔ ∀ t : ℝ, R.exp (t • x) ∈ P.leviSubgroup := by
  constructor
  · intro hx t
    exact (P.leviExp ⟨t • (x : 𝔸), P.leviLie.smul_mem t hx⟩).property
  · intro h
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    have := moduleNormedRing_completeSpace 𝔸
    refine P.mem_leviLie.mpr ⟨x.property, fun H hH => commute_of_forall_exp_smul fun t => ?_⟩
    have hc := (P.toUnits_mem_leviUnits_iff.mpr (h t)).2 H hH
    rw [R.coe_toUnits_exp] at hc
    exact hc

private theorem levi_transport {a : G ≃* G} (he : ∀ x, a (R.exp x) = R.exp (φ x))
    (hm : ∀ g, a g ∈ Q.leviSubgroup ↔ g ∈ P.leviSubgroup) (x : R.lieAlgebra) :
    (φ x : 𝔸) ∈ Q.leviLie ↔ (x : 𝔸) ∈ P.leviLie := by
  rw [levi_iff, levi_iff]
  apply forall_congr'
  intro t
  rw [← map_smul, ← he, hm]

/-- Transporting a Levi subgroup transports the split part. -/
theorem maps_split {a : G ≃* G} (he : ∀ x, a (R.exp x) = R.exp (φ x))
    (hs : ∀ Z ∈ R.lieSplitComponent, φ Z ∈ R.lieSplitComponent)
    (hm : ∀ g, a g ∈ Q.leviSubgroup ↔ g ∈ P.leviSubgroup) (Y : P.splitPart) :
    (φ (P.splitLieMap Y) : 𝔸) ∈ Q.splitPart := by
  have hL := levi_transport he hm
  have hc (x : R.lieAlgebra) (hx : (x : 𝔸) ∈ Q.leviLie) : ⁅φ (P.splitLieMap Y), x⁆ = 0 := by
    obtain ⟨z, rfl⟩ := φ.surjective x
    have hz := (P.mem_leviLie.mp ((hL z).mp hx)).2 Y Y.property
    have heq : ⁅P.splitLieMap Y, z⁆ = 0 := Subtype.ext (sub_eq_zero.mpr hz.eq.symm)
    exact (φ.map_lie _ _).symm.trans (by rw [heq, map_zero])
  have hn := hc (R.daggerLie (φ (P.splitLieMap Y)))
    (Q.dagger_mem_leviLie ((hL _).mpr (P.splitPart_le_leviLie Y.property)))
  apply Q.mem_splitPart _ (φ (P.splitLieMap Y)).property
  · exact congrArg Subtype.val (self_adjoint P Y φ hs hn)
  · intro x hx hm'
    have h := hc ⟨x,hx⟩ (Q.mem_leviLie.mpr ⟨hx, fun H hH => (hm' H hH).symm⟩)
    exact sub_eq_zero.mp (congrArg Subtype.val h)

private theorem split_le (hm : P.leviSubgroup = Q.leviSubgroup) : P.splitPart ≤ Q.splitPart := by
  intro x hx
  exact maps_split (P := P) (Q := Q) (a := MulEquiv.refl G) (φ := LieEquiv.refl)
    (fun _ => rfl) (fun _ hz => hz) (fun g => by rw [hm]; rfl) ⟨x,hx⟩

private theorem central_period (hR : R.IsInnerType) {δ : X}
    (he : ∀ x, B.ad δ (R.exp x) = R.exp (θ x))
    (hp : ∃ n : ℕ, 0 < n ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[n] z = z) :
    ∃ n : ℕ, 0 < n ∧ ∀ Z ∈ center ℝ R.lieAlgebra, θ^[n] Z = Z := by
  obtain ⟨n, hn, h⟩ := hp
  refine ⟨n, hn, fun Z hz => ?_⟩
  have hi : Function.Semiconj R.exp θ (B.ad δ) := fun x => (he x).symm
  have hm (t : ℝ) : R.exp (t • Z) ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    have hf := R.exp_adjoint_eq g (t • Z)
    rw [map_smul, innerTypeLieCenter 𝔸 G R hR g Z hz] at hf
    exact mul_inv_eq_iff_eq_mul.mp hf.symm
  have eq (t : ℝ) : R.exp (t • θ^[n] Z) = R.exp (t • Z) := by
    have hs : Function.Semiconj (fun x : R.lieAlgebra => t • x) θ θ := fun x => (map_smul θ t x).symm
    exact (congrArg R.exp (hs.iterate_right n Z)).trans ((hi.iterate_right n _).trans (h _ (hm t)))
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have h₁ := R.hasDerivAt_toUnits_exp_smul (θ^[n] Z)
  simp only [eq] at h₁
  exact Subtype.ext (h₁.unique (R.hasDerivAt_toUnits_exp_smul Z))

private theorem change_point (hR : R.IsInnerType) {δ : X}
    (he : ∀ x, B.ad δ (R.exp x) = R.exp (θ x)) (γ : X) :
    ∃ φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra, (∀ Z ∈ center ℝ R.lieAlgebra, φ Z = θ Z) ∧
      ∀ x, B.ad γ (R.exp x) = R.exp (φ x) := by
  obtain ⟨g, rfl⟩ := (B.left_bijective δ).surjective γ
  refine ⟨θ.trans (R.adjointLie g), fun Z hz => ?_, fun x => ?_⟩
  · exact innerTypeLieCenter 𝔸 G R hR g (θ Z) (Langlands.Endoscopy.Archimedean.SplitAction.central θ Z hz)
  · change B.ad (B.left g δ) (R.exp x) = R.exp (R.adjoint g (θ x))
    rw [R.exp_adjoint_eq, ← he]
    apply (B.chart (B.left g δ)).injective
    have had (y : X) : B.left (B.ad y (R.exp x)) y = B.right y (R.exp x) :=
      (B.chart y).apply_symm_apply _
    change B.left (B.ad (B.left g δ) (R.exp x)) (B.left g δ) =
      B.left (g * B.ad δ (R.exp x) * g⁻¹) (B.left g δ)
    rw [had, B.commute, ← B.mul_left, inv_mul_cancel_right, B.mul_left, had]

attribute [local instance 100] LieRing.ofAssociativeRing in
private theorem split_action (P : ParabolicPair R) (hR : R.IsInnerType) {δ : X}
    (he : ∀ x, B.ad δ (R.exp x) = R.exp (θ x))
    (hs : ∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent)
    (γ : X) (hm : ∀ g, B.ad γ g ∈ P.leviSubgroup ↔ g ∈ P.leviSubgroup) :
    ∃ A ∈ splitActions P θ, ∀ Y, B.ad γ (P.splitPartExp Y) = (P.splitPartExp (A Y) : G) := by
  obtain ⟨φ, hc, hφ⟩ := change_point hR he γ
  have hs' (Z) (hz : Z ∈ R.lieSplitComponent) : φ Z ∈ R.lieSplitComponent := by
    rw [hc Z hz.2]
    exact hs Z hz
  let A : Module.End ℝ P.splitPart :=
    ((R.lieAlgebra.toSubmodule.subtype.comp φ.toLinearEquiv.toLinearMap).comp
      P.splitLieMap).codRestrict P.splitPart (maps_split hφ hs' hm)
  exact ⟨A, ⟨φ, hc, fun _ => rfl⟩, fun Y => hφ (P.splitLieMap Y)⟩

/-- The split character and the regularity condition are independent of
the parabolic pair realizing the given Levi subgroup. -/
theorem regular_exponent {ω : G →* ℂ} {p : NormalizerLift.{u,v,w} B ω}
    {P₀ : ParabolicPair R} (hp : p.IsElliptic P₀) (hP : P.leviSubgroup = p.levi) :
    p.Regular P ∧ ∃ ν : P.ComplexDual, (∀ Y, (ν Y).re = 0) ∧
      ∀ Y x, (p.onLevi P hP).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x := by
  obtain ⟨Q, hQ, μ, _, hreg, _, _, hi, he, _⟩ := hp.2.2
  have h := hP.trans hQ.symm
  let i := Submodule.inclusion (split_le h)
  let j := Submodule.inclusion (split_le h.symm)
  constructor
  · unfold NormalizerLift.Regular at hreg ⊢
    rw [← hreg]
    ext a
    exact and_congr ⟨fun ⟨Y, hy⟩ => ⟨i Y, hy⟩, fun ⟨Y, hy⟩ => ⟨j Y, hy⟩⟩ Iff.rfl
  · let ν : P.ComplexDual := (show Q.splitPart →ₗ[ℝ] ℂ from μ).comp i
    exact ⟨ν, fun Y => hi (i Y), fun Y x => he (i Y) x⟩

end NormalizerSplit

open NormalizerSplit

theorem normalizerSplit : NormalizerSplitStatement.{u,v,w,d,k} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ P X B δ θ hR he hs hp
  obtain ⟨hf, h⟩ := splitActions_finite P θ
  have hper := h (central_period hR he hp)
  constructor
  · intro γ hm
    obtain ⟨A, ha, heq⟩ := split_action P hR he hs γ hm
    exact ⟨A, ha, hper A ha, heq⟩
  · intro ω hw σ I s
    apply ((ellipticRestriction P₀ P B ω hw σ (splitActions P θ) hf hper).2 s).subset
    rintro i ⟨hP, hU⟩
    have hm (g : G) : B.ad (s.rep i).val.point g ∈ P.leviSubgroup ↔ g ∈ P.leviSubgroup := by
      rw [hP]
      exact (s.rep i).val.normalizes g
    obtain ⟨A, ha, heq⟩ := split_action P hR he hs (s.rep i).val.point hm
    obtain ⟨hreg, ν, _, hν⟩ := regular_exponent (s.rep i).property.1 hP
    exact ⟨A, ha, ν, hP, hreg, heq, hν, hU⟩

end Langlands.Endoscopy.Archimedean
