import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliary
import Langlands.Endoscopy.GeometricTransfer.ArchTestFamily

/-! # Differentiating an auxiliary identification -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Set
open scoped CategoryTheory.MonObj ContDiff Manifold Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Glue
open Langlands.Archimedean Langlands.Analysis Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology ArchTest
open SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

universe u
variable {F : Type u} [RCLike F] {H J K L : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine L.X.left]
  [LocallyOfFiniteType J.X.hom] [LocallyOfFiniteType L.X.hom]
  {θ : H ≅ H} {φ : J ≅ J} {κ : K ≅ K} {ψ : L ≅ L} {E : Auxiliary θ φ} {B : Auxiliary κ ψ}
  {S : StableData E} {D : StableData B}
  {W V : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V (rationalPoints L)]
  (A : Glue S D W V)

/-- The fibre product is closed under the torsor operation, and the multiplier
transforms by a character. Using three points avoids choosing an origin. -/
def Equivariant : Prop :=
  ∀ {a b p : rationalPoints J} {x y q : rationalPoints L},
    A.base (E.project a) = B.project x →
    A.base (E.project b) = B.project y →
    A.base (E.project p) = B.project q →
    A.base (E.project (a * b⁻¹ * p)) = B.project (x * y⁻¹ * q) ∧
    A.weight (a * b⁻¹ * p) (x * y⁻¹ * q) =
      A.weight a x * (A.weight b y)⁻¹ * A.weight p q

theorem Equivariant.symm {A : Glue S D W V} (h : A.Equivariant) : A.symm.Equivariant := by
  intro x y q a b p ha hb hp
  obtain ⟨he, hw⟩ := h (A.base.symm_apply_eq.mp ha).symm (A.base.symm_apply_eq.mp hb).symm
    (A.base.symm_apply_eq.mp hp).symm
  refine ⟨A.base.symm_apply_eq.mpr he.symm, ?_⟩
  simp only [Glue.symm, hw, mul_inv]

local notation "IW" => 𝓘(ℝ, W)
local notation "IV" => 𝓘(ℝ, V)
local notation "Cℂ" => 𝓘(ℝ, ℂ)
local notation "G₁" => rationalPoints J
local notation "G₂" => rationalPoints L

variable [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints L)]

/-- A local lift of translations, with the multiplier normalized at the identity. -/
private theorem translate (h : A.Equivariant) :
    ∃ (t : G₂ → G₁) (c : G₂ → ℂ),
      t 1 = 1 ∧ c 1 = 1 ∧ MDifferentiableAt IV IW t 1 ∧ MDifferentiableAt IV Cℂ c 1 ∧
      ∀ p q, A.base (E.project p) = B.project q → ∀ᶠ y in 𝓝 (1 : G₂),
        A.base (E.project ((t y)⁻¹ * p)) = B.project (y⁻¹ * q) ∧
        (A.weight ((t y)⁻¹ * p) (y⁻¹ * q) : ℂ) = c y * (A.weight p q : ℂ) := by
  obtain ⟨s, hs, he, hw⟩ := A.forward 1
  let w (y : G₂) := (A.weight (s y) y : ℂ)
  let t (y : G₂) := s 1 * (s y⁻¹)⁻¹
  let c (y : G₂) := w y⁻¹ * (w 1)⁻¹
  have hi : ContMDiffAt IV IV ∞ Inv.inv (1 : G₂) := (contMDiff_inv IV ∞) _
  have hs' : ContMDiffAt IV IW ∞ s ((1 : G₂)⁻¹) := by rwa [inv_one]
  have hw' : ContMDiffAt IV Cℂ ∞ w ((1 : G₂)⁻¹) := by rw [inv_one]; exact hw
  have ht : ContMDiffAt IV IW ∞ t 1 := contMDiffAt_const.mul (hs'.comp 1 hi).inv
  have M : ContMDiff 𝓘(ℝ, ℂ × ℂ) Cℂ ∞ (fun z : ℂ × ℂ => z.1 * z.2) :=
    contDiff_mul.contMDiff
  have hc : ContMDiffAt IV Cℂ ∞ c 1 :=
    (M _).comp 1 ((hw'.comp 1 hi).prodMk_space contMDiffAt_const)
  refine ⟨t, c, by simp [t], ?_, ht.mdifferentiableAt (by simp),
    hc.mdifferentiableAt (by simp), ?_⟩
  · simp only [c, inv_one, mul_inv_cancel₀ (show w 1 ≠ 0 from (A.weight (s 1) 1).ne_zero)]
  intro p q hp
  have hin : Tendsto (Inv.inv : G₂ → G₂) (𝓝 1) (𝓝 1) := by
    simpa only [inv_one] using hi.continuousAt.tendsto
  filter_upwards [hin.eventually he] with y hy
  obtain ⟨h₁, h₂⟩ := h hy he.self_of_nhds hp
  simp only [inv_one, mul_one] at h₁ h₂
  simp only [t, mul_inv_rev, inv_inv, h₁, h₂, c, w, Units.val_mul, Units.val_inv_eq_inv_val,
    and_self]

/-- Pointwise gluing without a support condition. -/
def Related (f : smoothFunctions (G := G₁) IW) (g : smoothFunctions (G := G₂) IV) : Prop :=
  ∀ p q, A.base (E.project p) = B.project q → g.val q = (A.weight p q : ℂ) * f.val p

set_option backward.isDefEq.respectTransparency false in
private theorem differentiate (h : A.Equivariant) (X : GroupLieAlgebra IV G₂) :
    ∃ (Y : GroupLieAlgebra IW G₁) (z : ℂ), ∀ f g, A.Related f g →
      A.Related (direction IW Y f + z • f) (direction IV X g) := by
  obtain ⟨t, c, ht, hc, dt, dc, hm⟩ := A.translate h
  refine ⟨mfderiv IV IW t 1 X, mvfderiv IV c 1 X, ?_⟩
  intro f g hr p q hp
  let u (a : G₁) := f.val (a⁻¹ * p)
  let w := (A.weight p q : ℂ)
  let k := fun _ : G₂ => w
  have eq : (fun y : G₂ => g.val (y⁻¹ * q)) =ᶠ[𝓝 1] (c * k) * (u ∘ t) := by
    filter_upwards [hm p q hp] with y hy
    rw [hr _ _ hy.1, hy.2]
    rfl
  have hu : ContMDiff IW Cℂ ∞ u :=
    (show ContMDiff IW Cℂ ∞ f.val from f.property).comp
      ((contMDiff_inv IW ∞).mul contMDiff_const)
  have dk : HasMFDerivAt IV Cℂ k 1 0 := hasMFDerivAt_const ..
  have du : MDifferentiableAt IV Cℂ (u ∘ t) 1 :=
    (hu.mdifferentiableAt (by simp)).comp 1 dt
  have hd := ((dc.hasMFDerivAt.mul dk).mul du.hasMFDerivAt).mfderiv
  change leftRegularDirectionalValue IV X g.val q =
    w * (leftRegularDirectionalValue IW (mfderiv IV IW t 1 X) f.val p + mvfderiv IV c 1 X * f.val p)
  rw [leftRegularDirectionalValue_eq, leftRegularDirectionalValue_eq, eq.mfderiv_eq, hd]
  have hu1 : (u ∘ t) 1 = f.val p := by simp [u, ht]
  have he := mvfderiv_comp_apply_of_eq (I := IW) (I' := IV) 1
    (hu.mdifferentiableAt (by simp)) dt ht X
  change ((c * k) 1 • mvfderiv IV (u ∘ t) 1 +
    (u ∘ t) 1 • (c 1 • (0 : TangentSpace IV (1 : G₂) →L[ℝ] ℂ) + k 1 • mvfderiv IV c 1)) X =
    w * (mvfderiv IW u 1 (mfderiv IV IW t 1 X) + mvfderiv IV c 1 X * f.val p)
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, _root_.zero_apply,
    he, hu1, Pi.mul_apply, hc, k]
  ring

variable {P : Type*} [TopologicalSpace P]
  {f : P → smoothFunctions (G := rationalPoints J) 𝓘(ℝ, W)}
  {g : P → smoothFunctions (G := rationalPoints L) 𝓘(ℝ, V)}

omit [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints L)] in
private theorem joint (hf : ContinuousWords f) (hr : ∀ a, A.Related (f a) (g a)) :
    Continuous fun z : P × G₂ => (g z.1).val z.2 := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨s, hs, he, hw⟩ := A.forward z.2
  have hw' := hw.continuousAt.comp (x := z) continuousAt_snd
  have hf' : Continuous fun x : P × G₁ => (f x.1).val x.2 := hf []
  apply (hw'.mul (hf'.continuousAt.comp
    (continuousAt_fst.prodMk_nhds (hs.continuousAt.comp continuousAt_snd)))).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto z).eventually he] with x hx
  exact hr x.1 _ _ hx

theorem continuousWords (h : A.Equivariant)
    (hf : ContinuousWords f) (hr : ∀ a, A.Related (f a) (g a)) : ContinuousWords g := by
  intro w
  suffices ∃ b : P → smoothFunctions (G := G₁) IW, ContinuousWords b ∧
      ∀ a, A.Related (b a) (word IV w (g a)) by
    obtain ⟨b, hb, he⟩ := this
    exact A.joint (g := fun a => word IV w (g a)) hb he
  induction w with
  | nil => exact ⟨f, hf, hr⟩
  | cons X w ih =>
    obtain ⟨b, hb, he⟩ := ih
    obtain ⟨Y, z, hz⟩ := A.differentiate h X
    exact ⟨_, (hb.direction Y).add (hb.smul z), fun a => hz _ _ (he a)⟩

variable [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType K.X.hom]

theorem continuous_tests (h : A.Equivariant) :
    Continuous[(aux S W).topology, (aux D V).topology] A.tests := by
  let := (aux S W).topology
  let : LocallyCompactSpace G₁ := rationalPoint_locallyCompactSpace F J
  apply (aux S W).continuous_of_words (aux D V) A.tests.toLinearMap
  · intro R
    refine ⟨⟨_, R.isCompact.image A.base.continuous⟩, ?_⟩
    intro f hf q hq
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := (A.support_subset f) ⟨q, hq, rfl⟩
    exact ⟨_, hf hp, he⟩
  exact A.continuousWords h (aux S W).continuousWords fun f _ _ he => A.tests_apply f he

/-- The identification for the locally convex inductive limit topologies. -/
def homeo (h : A.Equivariant) :
    letI := (aux S W).topology
    letI := (aux D V).topology
    (aux S W).tests ≃L[ℂ] (aux D V).tests :=
  let := (aux S W).topology
  let := (aux D V).topology
  { A.tests with
    continuous_toFun := A.continuous_tests h
    continuous_invFun := A.symm.continuous_tests h.symm }

end Langlands.Endoscopy.GeometricTransfer.ArchIntegrals.Glue
