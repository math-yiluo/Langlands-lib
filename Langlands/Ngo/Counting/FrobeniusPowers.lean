import Langlands.Ngo.Counting.GaloisDensity
import Langlands.Ngo.Counting.FrobeniusClasses

/-! # Comparing traces over all finite extensions via twisted points -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory PreGaloisCategory AlgebraicGeometry ProEtale Scheme.FiniteEtale

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Finite k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
  (t : Spec (.of (AlgebraicClosure k)) ⟶ S)

/-- Existence on each Galois cover of a twisted point for every deck transformation. -/
def TwistedPointCondition [ConnectedSpace S] : Prop :=
  ∀ (P : S.FiniteEtale) [IsGalois P] (r : Aut P), HasTwistedPoint p P r

/-- On a single finite fiber, any prescribed positive power can be replaced
by one above an arbitrary threshold. -/
theorem exists_large_power_on_fiber (x : S.finitePoints) (P : S.FiniteEtale)
    (z : (fiber (finitePointLift p x)).obj P) (m N : ℕ) :
    ∃ n : ℕ, (finitePointFrobenius p x ^ (N + n + 1)) • z =
      (finitePointFrobenius p x ^ m) • z := by
  let F := fiber (finitePointLift p x)
  let g := finitePointFrobenius p x
  let e : Aut F →* Aut (F.obj P) := (Pi.evalMonoidHom _ P).comp (autEmbedding F)
  have hpos : 0 < orderOf (e g) := orderOf_pos _
  let d := m + orderOf (e g) * (N + 1)
  have hd : N + 1 ≤ d := by
    exact le_add_left (Nat.le_mul_of_pos_left _ hpos)
  have h : e (g ^ d) = e (g ^ m) := by
    unfold d
    rw [map_pow, map_pow, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, mul_one]
  refine ⟨d - (N + 1), ?_⟩
  rw [show N + (d - (N + 1)) + 1 = d by omega]
  exact congrArg (fun b : Aut (F.obj P) => b.asIso.hom z) h

variable (N : S.finitePoints → ℕ)

/-- The union of the conjugacy classes of powers of local geometric Frobenius
with a separate lower cutoff at each finite point. -/
def frobeniusPowerClasses : Set (Aut (fiber t)) :=
  transportedClasses (fiber t)
    (fun i : S.finitePoints × ℕ => fiber (finitePointLift p i.1))
    (fun i => finitePointFrobenius p i.1 ^ (N i.1 + i.2 + 1))

/-- Discarding an initial segment at each point does not change the criterion. -/
theorem dense_frobeniusPowerClasses_iff [ConnectedSpace S] :
    Dense (frobeniusPowerClasses p t N) ↔ TwistedPointCondition p := by
  unfold frobeniusPowerClasses
  rw [dense_transportedClasses_iff]
  constructor
  · intro h P _ r
    obtain ⟨⟨x, n⟩, z, hz⟩ := h P r
    exact (hasTwistedPoint_iff p P r).mpr ⟨x, N x + n + 1, z, Nat.succ_pos _, hz⟩
  · intro h P _ r
    obtain ⟨x, m, z, _, hz⟩ := (hasTwistedPoint_iff p P r).mp (h P r)
    obtain ⟨n, hn⟩ := exists_large_power_on_fiber p x P z m (N x)
    exact ⟨(x, n), z, hn.trans hz⟩

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : LisseMonodromy ℓ S k) (A B : LisseSheaf ℓ S)

/-- Trace on a stalk over an extension of its residue field of degree `m`. -/
def lissePointPowerTrace (x : S.finitePoints) (m : ℕ) : PadicAlgCl ℓ :=
  (M.rep (finitePointLift p x) A).character (finitePointFrobenius p x ^ m)

theorem lissePointPowerTrace_eq (x : S.finitePoints) (m : ℕ) :
    lissePointPowerTrace p M A x m = LinearMap.trace (PadicAlgCl ℓ) _
      (M.rep (finitePointLift p x) A (finitePointFrobenius p x) ^ m) := by
  rw [lissePointPowerTrace, Representation.character, map_pow]

/-- Traces for all sufficiently large extensions of each residue field
characterize common lisse semisimplification under the twisted point condition. -/
theorem common_lisseModel_iff_powerTrace [ConnectedSpace S]
    (hM : M.IsEquivalenceAt t) (ht : TwistedPointCondition p) :
    (∃ D : LisseSheaf ℓ S, LisseModel M t A D ∧ LisseModel M t B D) ↔
      ∀ x m, N x < m → lissePointPowerTrace p M A x m = lissePointPowerTrace p M B x m := by
  let I := Σ x : S.finitePoints, ℕ × (fiber (finitePointLift p x) ≅ fiber t)
  let f : I → Aut (fiber t) := fun i => Aut.of (i.2.2.symm ≪≫
    (finitePointFrobenius p i.1 ^ (N i.1 + i.2.1 + 1)).asIso ≪≫ i.2.2)
  have hd : Dense {g : Aut (fiber t) | ∃ i r, g = r * f i * r⁻¹} := by
    apply ((dense_frobeniusPowerClasses_iff p t N).mpr ht).mono
    rintro g ⟨⟨x, n⟩, τ, rfl⟩
    exact ⟨⟨x, n, τ⟩, 1, by simp only [inv_one, mul_one, one_mul]; rfl⟩
  rw [common_lisseModel_iff M t A B hM f hd]
  have hc (x : S.finitePoints) (n : ℕ) (τ : fiber (finitePointLift p x) ≅ fiber t)
      (U : LisseSheaf ℓ S) :
      (M.rep t U).character (f ⟨x, n, τ⟩) = lissePointPowerTrace p M U x (N x + n + 1) :=
    character_at_transport t M U τ _
  constructor
  · intro h x m hm
    obtain ⟨τ⟩ := nonempty_iso_of_fiberFunctor (fiber (finitePointLift p x)) (fiber t)
    let n := m - (N x + 1)
    have he : m = N x + n + 1 := by unfold n; omega
    rw [he, ← hc x n τ A, ← hc x n τ B]
    exact h ⟨x, n, τ⟩
  · rintro h ⟨x, n, τ⟩
    rw [hc, hc]
    exact h x _ (by omega)

end Langlands.Ngo.Counting
