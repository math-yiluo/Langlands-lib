import Langlands.AbelianScheme.HomIsocrystalInjectivity
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAtPAction
import Langlands.Shimura.PEL.HarrisKottwitzFrobeniusAlgebra

/-! # The framed crystalline action of the Frobenius algebra -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open VirtualDatum

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    {B : AbelianScheme (Spec (CommRingCat.of k))} (Δ : VirtualDieudonne p k)
    {F : Type} [CommRing F] [Algebra ℚ F] (ρ : F →ₐ[ℚ] End0 B)

set_option quotPrecheck false
local notation "GB" => B.pDivisibleGroup p
local notation "QW" => FractionRing (WittVector p k)
local notation "MB" => Δ.realization.obj GB
local notation "S" => (MB).RationalSpace
local notation "j" => DieudonneModule.padicToWittFraction p k

/-- The completed operator action factors through the rational tower comparison. -/
theorem localPullAction_tower (z : ℚ_[p] ⊗[ℚ] F) :
    letI := Δ.charP
    letI := Δ.perfect
    localPullAction Δ ρ.toRingHom z = Δ.realization.rationalMap (G := GB) (H := GB)
      (rationalHomTowerMap p B B (((End.linearEquiv (R := ℚ) (X := Rationalization.of B)).toLinearMap.comp
        ρ.toLinearMap).baseChange ℚ_[p] z)) := by
  let := Δ.charP
  let := Δ.perfect
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [localPullAction_tmul, LinearMap.baseChange_tmul, rationalHomTowerMap_tmul,
      DieudonneRealization.rationalMap_smul]
    rfl

/-- Faithfulness on the rational abelian endomorphisms survives completion at `p`. -/
theorem localPullAction_injective (hρ : Function.Injective ρ) :
    letI := Δ.charP
    letI := Δ.perfect
    Function.Injective (localPullAction Δ ρ.toRingHom) := by
  let := Δ.charP
  let := Δ.perfect
  intro x y he
  rw [localPullAction_tower, localPullAction_tower] at he
  have h := rationalHomTowerMap_injective p B B (Δ.realization.rationalMap_injective he)
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[p])
    ((End.linearEquiv (R := ℚ) (X := Rationalization.of B)).toLinearMap.comp ρ.toLinearMap)
    ((End.linearEquiv (R := ℚ) (X := Rationalization.of B)).injective.comp hρ) h

variable [CharP k p] [PerfectRing k p] {K : Type} [Field K] [NumberField K]
    {A : Type} [Ring A] [Algebra ℚ A] [Algebra K A]
    {a : A →ₐ[ℚ] End0 B} {π : End0 B} (T : FrobeniusAlgebra K a π)
    {J : Type} [Field J] [Algebra ℚ J] [Algebra ℚ_[p] J]
local notation "V" => (J ⊗[ℚ] A)

/-- The linear comparison data from a virtual frame, with the period relation
expressed as right multiplication by `N`. -/
structure CrystalFrame (N : V) where
  embedding : J →+* QW
  extends_padic : ∀ b : ℚ_[p], embedding (algebraMap ℚ_[p] J b) = j b
  coord : V →+ Module.Dual QW S
  injective : Function.Injective coord
  span : Submodule.span QW (Set.range coord) = ⊤
  scalar : ∀ (b : J) x, coord (b • x) = embedding b • coord x
  left : ∀ (b : A) (x : V) (z : S), coord ((1 ⊗ₜ[ℚ] b) * x) z =
    coord x (Δ.pull p k B B (a b).asHom z)
  right : ∀ (x : V) (z : S), coord (x * N) z = coord x (Δ.pull p k B B π.asHom z)

namespace CrystalFrame
variable {Δ T} {N : J ⊗[ℚ] A} (e : CrystalFrame Δ (a := a) (π := π) N)

/-- A right multiplier realizing a rational endomorphism in these coordinates. -/
def Represents (s : End0 B) (u : V) : Prop :=
  ∀ (x : V) (z : S), e.coord (x * u) z = e.coord x (Δ.pull p k B B s.asHom z)

omit [PerfectRing k p] in
theorem unique {s : End0 B} {u v : V} (hu : e.Represents s u) (hv : e.Represents s v) : u = v := by
  apply e.injective
  apply LinearMap.ext; intro z
  simpa only [one_mul] using (hu 1 z).trans (hv 1 z).symm

omit [PerfectRing k p] [NumberField K] in
theorem represents_center (b : K) : e.Represents (a (algebraMap K A b))
    (1 ⊗ₜ[ℚ] algebraMap K A b) := by
  intro x z
  have hc : x * (1 ⊗ₜ[ℚ] algebraMap K A b) = (1 ⊗ₜ[ℚ] algebraMap K A b) * x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | tmul t u => simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.commutes b u]
  rw [hc, e.left]

omit [PerfectRing k p] in
theorem represents_add {s t : End0 B} {u v : V} (hu : e.Represents s u)
    (hv : e.Represents t v) : e.Represents (s+t) (u+v) := by
  intro x z
  rw [mul_add, map_add, LinearMap.add_apply, hu, hv]
  change _ = e.coord x (Δ.pull p k B B (s.asHom + t.asHom) z)
  rw [Δ.pull_add, LinearMap.add_apply, map_add]

omit [PerfectRing k p] in
theorem represents_mul {s t : End0 B} {u v : V} (hu : e.Represents s u)
    (hv : e.Represents t v) : e.Represents (t*s) (u*v) := by
  intro x z
  rw [← mul_assoc, hv, hu, end0_mul, Δ.pull_comp]
  rfl

variable (T)

omit [PerfectRing k p] in
theorem exists_multiplier (s : T.carrier) : ∃ u, e.Represents (T.inclusion s) u := by
  have hs : s ∈ Algebra.adjoin K {T.gen} := by rw [T.adjoin]; trivial
  induction hs using Algebra.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.mp hy, T.image]; exact ⟨N, e.right⟩
  | algebraMap b => rw [T.center]; exact ⟨_, e.represents_center b⟩
  | add s t _ _ hs ht =>
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := ht
    rw [map_add]; exact ⟨_, e.represents_add hu hv⟩
  | mul s t _ _ hs ht =>
    obtain ⟨u,hu⟩ := hs
    obtain ⟨v,hv⟩ := ht
    rw [mul_comm, map_mul]; exact ⟨_, e.represents_mul hu hv⟩

/-- The rational crystalline representation in regular-module coordinates. -/
def rational : T.carrier →ₐ[ℚ] V := by
  let f := fun s => (e.exists_multiplier T s).choose
  have hf : ∀ s, e.Represents (T.inclusion s) (f s) := fun s => (e.exists_multiplier T s).choose_spec
  have h₀ := e.represents_center (0 : K)
  have h₁ := e.represents_center (1 : K)
  rw [map_zero, map_zero, TensorProduct.tmul_zero] at h₀
  rw [map_one, map_one, ← Algebra.TensorProduct.one_def] at h₁
  exact RingHom.toRatAlgHom ({
    toFun := f
    map_zero' := e.unique (hf 0) (by rw [map_zero]; exact h₀)
    map_one' := e.unique (hf 1) (by rw [map_one]; exact h₁)
    map_add' := fun s t => e.unique (hf _) (by rw [map_add]; exact e.represents_add (hf s) (hf t))
    map_mul' := fun s t => e.unique (hf _) (by rw [mul_comm, map_mul]; exact e.represents_mul (hf s) (hf t))
  } : T.carrier →+* V)

section
omit [PerfectRing k p]

theorem rational_spec (s : T.carrier) : e.Represents (T.inclusion s) (e.rational T s) :=
  (e.exists_multiplier T s).choose_spec

theorem rational_gen : e.rational T T.gen = N :=
  e.unique (e.rational_spec T _) (by rw [T.image]; exact e.right)

theorem rational_center (b : K) : e.rational T (algebraMap K T.carrier b) =
    1 ⊗ₜ[ℚ] algebraMap K A b :=
  e.unique (e.rational_spec T _) (by rw [T.center]; exact e.represents_center b)

/-- The extension of the crystalline action to the frame field. -/
def realization : J ⊗[ℚ] T.carrier →ₐ[J] V :=
  AlgHom.liftEquiv ℚ J T.carrier V (e.rational T)

theorem realization_tmul (b : J) (s : T.carrier) :
    e.realization T (b ⊗ₜ[ℚ] s) = b • e.rational T s := rfl

end

variable [IsScalarTower ℚ ℚ_[p] J]
local notation "inc" => (IsScalarTower.toAlgHom ℚ ℚ_[p] J)

theorem padic_spec (u : ℚ_[p] ⊗[ℚ] T.carrier) (x : V) (z : S) :
    e.coord (x * e.realization T (AlgebraInvolution.changeCoefficients inc u)) z =
      e.coord x (localPullAction Δ T.inclusion.toRingHom u z) := by
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, mul_add, map_add, LinearMap.add_apply,
      hu, hv, map_add, LinearMap.add_apply, map_add]
  | tmul b s =>
    rw [AlgebraInvolution.changeCoefficients_tmul, e.realization_tmul, mul_smul_comm,
      e.scalar, LinearMap.smul_apply, IsScalarTower.coe_toAlgHom', e.extends_padic,
      e.rational_spec T s x z, localPullAction_tmul, LinearMap.smul_apply, map_smul]
    rfl

/-- The completed action is faithful because the frame spans the full dual. -/
theorem padic_injective : Function.Injective (fun u : ℚ_[p] ⊗[ℚ] T.carrier =>
    e.realization T (AlgebraInvolution.changeCoefficients inc u)) := by
  intro u v huv
  dsimp only at huv
  apply localPullAction_injective Δ T.inclusion T.injective
  apply LinearMap.ext; intro z
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff QW _).mp
  intro l
  have hl : l ∈ Submodule.span QW (Set.range e.coord) := by rw [e.span]; trivial
  induction hl using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨x,rfl⟩ := hl
    rw [map_sub, ← e.padic_spec, ← e.padic_spec, huv, sub_self]
  | zero => rfl
  | add l m _ _ hl hm => rw [LinearMap.add_apply, hl, hm, add_zero]
  | smul b l _ hl => rw [LinearMap.smul_apply, hl, smul_zero]

end CrystalFrame
end Langlands.Shimura.PEL.KottwitzPointCount
