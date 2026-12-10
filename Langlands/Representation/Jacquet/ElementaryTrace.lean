import Langlands.BaseChange.ElementaryFunction
import Langlands.BaseChange.TwistedCharacter.Basic
import Langlands.Group.HaarModulus
import Langlands.Representation.Jacquet.Coinvariants
import Langlands.Representation.Jacquet.IwahoriContraction
import Mathlib.GroupTheory.DoubleCoset

/-! # Elementary traces on unnormalized Jacquet coinvariants -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Jacquet

open BaseChange MeasureTheory
open Shimura (CompactOpenLevel)
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The factorized level `J` computes the saturation under `K` when the `J`-saturation
is the contracting double coset and transporters between Levi points lie in `J`. -/
structure IsElementaryTraceLevel (K J : CompactOpenLevel G) (N M Nbar : Subgroup G)
    (t : G) (σ : MulAut G) : Prop where
  le : J.subgroup ≤ K.subgroup
  levi_eq : J.subgroup ⊓ M = K.subgroup ⊓ M
  contraction : IsIwahoriContraction J.openSubgroup N M Nbar t
  doubleCoset : elementarySupport J M t σ = DoubleCoset.doubleCoset t J.subgroup J.subgroup
  transporter : ∀ k ∈ K.subgroup, ∀ m ∈ K.subgroup ⊓ M, ∀ m' ∈ K.subgroup ⊓ M,
    k⁻¹ * m * t * σ k = m' * t → k ∈ J.subgroup

section Operators

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
  (N M : Subgroup G) (hMN : M ≤ Subgroup.normalizer (N : Set G)) (K : Subgroup G)

/-- The central Levi element acts on the fixed vectors of the unnormalized Jacquet module. -/
def elementaryJacquetAction (t : Subgroup.center M) :
    Module.End ℂ (fixedVectors (action ρ N M hMN) (K.comap M.subtype)) :=
  (action ρ N M hMN t.val).restrict (fun x hx k => by
    change action ρ N M hMN k.val (action ρ N M hMN t.val x) = _
    rw [← Module.End.mul_apply, ← map_mul, Subgroup.mem_center_iff.mp t.property k.val,
      map_mul, Module.End.mul_apply]
    exact congrArg (action ρ N M hMN t.val) (hx k))

variable {σ : MulAut G}

/-- The cyclic intertwiner descends to the actual quotient by `N`-relations. -/
def coinvariantTwist (A : ρ.Equiv (ρ.comp σ.toMonoidHom))
    (hσN : ∀ g, σ g ∈ N ↔ g ∈ N) : Module.End ℂ (Coinvariants ρ N) :=
  lift ρ N ((mk ρ N).comp A.toLinearMap) (by
    intro n
    ext v
    change mk ρ N (A (ρ n v)) = mk ρ N (A v)
    have h := congrArg (fun f : Module.End ℂ V => f v) (A.isIntertwining' (n : G))
    change A (ρ n v) = ρ (σ n) (A v) at h
    rw [h]
    exact mk_apply_subgroup ρ N ⟨σ n, (hσN n).mpr n.property⟩ (A v))

/-- On the fixed vectors, the twisted Jacquet operator is the descended cyclic
intertwiner followed by the unnormalized action of the central Levi element. -/
def twistedElementaryJacquetAction (A : ρ.Equiv (ρ.comp σ.toMonoidHom))
    (hσN : ∀ g, σ g ∈ N ↔ g ∈ N) (hσM : ∀ g, σ g ∈ M ↔ g ∈ M)
    (hσK : ∀ g, σ g ∈ K ↔ g ∈ K) (t : Subgroup.center M) :
    Module.End ℂ (fixedVectors (action ρ N M hMN) (K.comap M.subtype)) :=
  elementaryJacquetAction ρ N M hMN K t * (coinvariantTwist ρ N A hσN).restrict (by
    intro x hx k
    obtain ⟨v, rfl⟩ := mk_surjective ρ N x
    have hk : k.val.val ∈ K := k.property
    have hM' : σ.symm k.val.val ∈ M := (hσM _).mp
      (by simpa only [MulEquiv.apply_symm_apply] using k.val.property)
    have hK' : σ.symm k.val.val ∈ K := (hσK _).mp
      (by simpa only [MulEquiv.apply_symm_apply] using hk)
    let k' : K.comap M.subtype := ⟨⟨σ.symm k.val.val, hM'⟩, hK'⟩
    change action ρ N M hMN k.val (coinvariantTwist ρ N A hσN (mk ρ N v)) = _
    have heq : action ρ N M hMN k.val (coinvariantTwist ρ N A hσN (mk ρ N v)) =
        coinvariantTwist ρ N A hσN (action ρ N M hMN k'.val (mk ρ N v)) := by
      change mk ρ N (ρ k.val.val (A v)) = mk ρ N (A (ρ (σ.symm k.val.val) v))
      have h := congrArg (fun f : Module.End ℂ V => f v)
        (A.isIntertwining' (σ.symm k.val.val))
      change A (ρ (σ.symm k.val.val) v) = ρ (σ (σ.symm k.val.val)) (A v) at h
      rw [h, MulEquiv.apply_symm_apply]
    exact heq.trans (congrArg (coinvariantTwist ρ N A hσN) (hx k')))

end Operators

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The inverse Haar modulus of conjugation on the actual unipotent radical. -/
def elementaryTraceDensity (N M : Subgroup G) (hN : IsClosed (N : Set G))
    (hMN : M ≤ Subgroup.normalizer (N : Set G)) (t : M) : ℂ :=
  (complexCharacter (HaarModulus.closedRestrictCharacter N hN M hMN) t : ℂ)⁻¹

variable [MeasurableSpace G] [BorelSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (μ : Measure G) [μ.IsHaarMeasure] (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
  (K J : CompactOpenLevel G) (N M Nbar : Subgroup G) (hN : IsClosed (N : Set G))
  (hM : IsClosed (M : Set G)) (hMN : M ≤ Subgroup.normalizer (N : Set G))
  (t : Subgroup.center M)

/-- The ordinary elementary trace is the density times the trace of `t` on
`K ∩ M`-fixed unnormalized Jacquet coinvariants. -/
def ElementaryTraceStatement : Prop :=
  IsElementaryTraceLevel K J N M Nbar t.val.val 1 →
  ∀ hopen : IsOpen (elementarySupport K M t.val.val 1),
    Module.Finite ℂ (fixedVectors (action ρ N M hMN) (K.subgroup.comap M.subtype)) ∧
    Character.distribution μ ρ hρ
        (elementaryTest K M t.val.val 1 μ hM continuous_id hopen) =
      elementaryTraceDensity N M hN hMN t.val *
        LinearMap.trace ℂ _ (elementaryJacquetAction ρ N M hMN K.subgroup t)

/-- The twisted formula on the generator component for a cyclic intertwiner of
period dividing `l`. The twist preserves the factorized level and its three factors. -/
def TwistedElementaryTraceStatement (l : ℕ) (σ : MulAut G)
    (A : ρ.Equiv (ρ.comp σ.toMonoidHom)) : Prop :=
  0 < l → σ ^ l = 1 → A.toLinearMap ^ l = 1 →
  IsElementaryTraceLevel K J N M Nbar t.val.val σ →
  (∀ g, σ g ∈ J.subgroup ↔ g ∈ J.subgroup) →
  (∀ g, σ g ∈ Nbar ↔ g ∈ Nbar) →
  ∀ (hσ : Continuous σ) (hσN : ∀ g, σ g ∈ N ↔ g ∈ N)
    (hσM : ∀ g, σ g ∈ M ↔ g ∈ M) (hσK : ∀ g, σ g ∈ K.subgroup ↔ g ∈ K.subgroup)
    (hopen : IsOpen (elementarySupport K M t.val.val σ)),
    Module.Finite ℂ (fixedVectors (action ρ N M hMN) (K.subgroup.comap M.subtype)) ∧
    twistedDistribution μ ρ hρ A.toLinearMap
        (elementaryTest K M t.val.val σ μ hM hσ hopen) =
      elementaryTraceDensity N M hN hMN t.val *
        LinearMap.trace ℂ _ (twistedElementaryJacquetAction ρ N M hMN K.subgroup A hσN hσM hσK t)

end Langlands.Jacquet
