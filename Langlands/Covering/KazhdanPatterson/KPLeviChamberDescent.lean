import Langlands.Covering.KazhdanPatterson.KPLeviChamberWeight

/-! # Intermediate Levi descent for chamber-weighted scalar sums -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open Filter _root_.Topology
open scoped Classical

variable {r n : ℕ} {c : ℤ} {B : BlockShape r} {F : Type} [Field F]

/-- A grouping of the blocks of `B` into larger Levi blocks. The distinguished
index in each part normalizes the roots of unity within that part. -/
structure Grouping (B : BlockShape r) (i : Fin B.length) where
  L : BlockShape r
  P : ∀ j, BlockShape (L.size j)
  e : (Σ j, Fin (P j).length) ≃ Fin B.length
  size_eq : ∀ j k, B.size (e ⟨j,k⟩) = (P j).size k
  anchor : Fin L.length
  pivot : ∀ j, Fin (P j).length
  anchor_eq : e ⟨anchor, pivot anchor⟩ = i

namespace Grouping

variable {i : Fin B.length} (D : Grouping B i)

abbrev Inner (n : ℕ) (F : Type) [Field F] := ∀ j, relativeRoots (D.P j) (D.pivot j) n F
abbrev Outer (n : ℕ) (F : Type) [Field F] := relativeRoots D.L D.anchor n F

/-- Multiply each inner tuple by the scalar of its group. -/
def combine (u : D.Inner n F) (v : D.Outer n F) : relativeRoots B i n F :=
  ⟨fun k => v.val (D.e.symm k).1 * (u (D.e.symm k).1).val (D.e.symm k).2, by
    have he : D.e.symm i = ⟨D.anchor, D.pivot D.anchor⟩ :=
      D.e.symm_apply_eq.mpr D.anchor_eq.symm
    dsimp only
    rw [he]
    exact (congrArg₂ (· * ·) v.property (u D.anchor).property).trans (one_mul _)⟩

theorem combine_apply (u : D.Inner n F) (v : D.Outer n F) (j : Fin D.L.length)
    (k : Fin (D.P j).length) : (D.combine u v).val (D.e ⟨j,k⟩) = v.val j * (u j).val k := by
  exact congrArg (fun q : Σ j, Fin (D.P j).length => v.val q.1 * (u q.1).val q.2)
    (D.e.symm_apply_apply ⟨j,k⟩)

/-- The relative scalar quotient is the product of the inner and outer quotients. -/
def rootEquiv (n : ℕ) (F : Type) [Field F] : D.Inner n F × D.Outer n F ≃ relativeRoots B i n F where
  toFun p := D.combine p.1 p.2
  invFun b := (fun j => ⟨fun k => (b.val (D.e ⟨j, D.pivot j⟩))⁻¹ * b.val (D.e ⟨j,k⟩),
    inv_mul_cancel _⟩, ⟨fun j => b.val (D.e ⟨j, D.pivot j⟩), by simp [D.anchor_eq, b.property]⟩)
  left_inv := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · funext j
      apply Subtype.ext
      funext k
      dsimp only
      rw [combine_apply, combine_apply, (u j).property, mul_one, inv_mul_cancel_left]
    · apply Subtype.ext
      funext j
      dsimp only
      rw [combine_apply, (u j).property, mul_one]
  right_inv b := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨j,l⟩,rfl⟩ := D.e.surjective k
    dsimp only
    rw [combine_apply]
    exact mul_inv_cancel_left _ _

private def transportBlock {d d' : ℕ} (h : d = d') (x : GeneralLinear d F) : GeneralLinear d' F :=
  h ▸ x

/-- View an element of the small Levi in a single group of blocks. -/
def component (x : B.Levi F) (j : Fin D.L.length) : (D.P j).Levi F :=
  fun k => transportBlock (D.size_eq j k) (x (D.e ⟨j,k⟩))

theorem component_pow (x : B.Levi F) (j : Fin D.L.length) (n : ℕ) :
    D.component (x ^ n) j = D.component x j ^ n := by
  have h {d d' : ℕ} (hd : d = d') (y : GeneralLinear d F) :
      transportBlock hd (y ^ n) = transportBlock hd y ^ n := by subst d'; rfl
  exact funext fun k => h (D.size_eq j k) _

theorem component_translate (x : B.Levi F) (b : Fin B.length → rootsOfUnity n F)
    (j : Fin D.L.length) : D.component (translate B x b) j =
      translate (D.P j) (D.component x j) (fun k => b (D.e ⟨j,k⟩)) := by
  have h {d d' : ℕ} (hd : d = d') (y : GeneralLinear d F) (a : Fˣ) :
      transportBlock hd (GeneralLinear.scalar a * y) =
        GeneralLinear.scalar a * transportBlock hd y := by subst d'; rfl
  exact funext fun k => h (D.size_eq j k) (x (D.e ⟨j,k⟩)) (b (D.e ⟨j,k⟩)).val

theorem component_primary {x : B.Levi F} (hx : KPPrimaryLevi B x) (j : Fin D.L.length) :
    KPPrimaryLevi (D.P j) (D.component x j) := by
  have h {d d' : ℕ} (hd : d = d') (y : GeneralLinear d F) (hy : KPPrimary y) :
      KPPrimary (transportBlock hd y) := by subst d'; exact hy
  exact fun k => h (D.size_eq j k) _ (hx _)

variable [CharZero F]

theorem chamberWeight_diagonal (a : RootFactors B F) (z : Fin B.length → ℂ) (x : B.Levi F)
    (b : rootsOfUnity n F) :
    chamberWeight B a z (translate B x (fun _ => b)) = chamberWeight B a z x := by
  have he : semisimpleCentralizer B (translate B x (fun _ => b)) = semisimpleCentralizer B x := by
    unfold semisimpleCentralizer
    rw [kpLeviSemisimple_translate, translate, map_mul]
    have hs : B.leviEmbedding F (B.blockScalarLevi F fun _ => b.val) = GeneralLinear.scalar b.val := by
      apply Units.ext
      change (B.blockScalar F (fun _ => b.val)).val = _
      rw [B.coe_blockScalar, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
    rw [hs]
    ext g
    simp only [Set.mem_ofPred_eq]
    have hd : Commute g (GeneralLinear.scalar b.val) :=
      (Matrix.GeneralLinearGroup.scalar_commute b.val g).symm
    exact ⟨fun h => by simpa only [inv_mul_cancel_left] using hd.inv_right.mul_right h,
      fun h => hd.mul_right h⟩
  unfold chamberWeight chamberValue
  simp only [he, unipotentOrbit_translate]

abbrev Factors (F : Type) [Field F] := ∀ j, RootFactors (D.P j) F
abbrev Direction := ∀ j, Fin (D.P j).length → ℂ

/-- The product of weights for the factors of the intermediate Levi. -/
def weight (a : D.Factors F) (z : D.Direction) (x : B.Levi F) : ℂ :=
  ∏ j, chamberWeight (D.P j) (a j) (z j) (D.component x j)

theorem weight_combine (a : D.Factors F) (z : D.Direction) (x : B.Levi F)
    (u : D.Inner n F) (v : D.Outer n F) :
    D.weight a z (translate B x (D.combine u v).val) =
      ∏ j, chamberWeight (D.P j) (a j) (z j)
        (translate (D.P j) (D.component x j) (u j).val) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [component_translate, ← chamberWeight_diagonal (a j) (z j)
    (translate (D.P j) (D.component x j) (u j).val) (v.val j)]
  congr 1
  unfold translate
  rw [← mul_assoc, ← map_mul]
  simp only [combine_apply]
  rfl

variable [NeZero n]

/-- The inner weighted sum collapses after summing a test over the outer scalars. -/
theorem weighted_sum (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi F} (hx : KPPrimaryLevi B x) (a : D.Factors F) (z : D.Direction)
    (hz : ∀ j, Function.Injective (z j)) (f : relativeRoots B i n F → ℂ) {y : ℂ}
    (hf : ∀ u : D.Inner n F, ∑' v : D.Outer n F, f (D.combine u v) = y) :
    ∑' b : relativeRoots B i n F, D.weight a z (translate B x b.val) * f b =
      D.weight a z (x ^ n) * y := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  rw [← (D.rootEquiv n F).tsum_eq, tsum_fintype, Fintype.sum_prod_type]
  have h := chamberWeight_product_sum D.P hζ (h1.block D.L) (D.component x)
    (D.component_primary hx) D.pivot a z hz
  simp only [tsum_fintype] at h hf
  simp only [rootEquiv, Equiv.coe_fn_mk, weight_combine, ← Finset.mul_sum, hf, ← Finset.sum_mul, h]
  simp only [weight, component_pow]

/-- Pass from matching sums on the regular locus to matching limits.
Only the expansions summed over intermediate Levi groups need to converge. -/
theorem compare_limits (hζ : (primitiveRoots n F).Nonempty) (h1 : KPMezoAssumptionOne n r c)
    {x : B.Levi F} (hx : KPPrimaryLevi B x) {Λ T : Type*} [Fintype Λ]
    (G : Λ → Grouping B i) {l : Filter T} [l.NeBot]
    (a : ∀ k, T → (G k).Factors F) (z : ∀ k, (G k).Direction)
    (hz : ∀ k j, Function.Injective (z k j))
    (f : Λ → T → relativeRoots B i n F → ℂ) (g : Λ → T → ℂ)
    (hreg : ∀ᶠ t in l, ∀ k (u : (G k).Inner n F),
      ∑' v : (G k).Outer n F, f k t ((G k).combine u v) = g k t)
    {U : relativeRoots B i n F → ℂ} {V : ℂ}
    (hf : ∀ b : relativeRoots B i n F, Tendsto
      (fun t => ∑ k, (G k).weight (a k t) (z k) (translate B x b.val) * f k t b) l (𝓝 (U b)))
    (hg : Tendsto (fun t => ∑ k, (G k).weight (a k t) (z k) (x ^ n) * g k t) l (𝓝 V)) :
    ∑' b, U b = V := by
  let : Fintype (rootsOfUnity n F) := Fintype.ofFinite _
  rw [tsum_fintype]
  refine tendsto_nhds_unique (tendsto_finsetSum Finset.univ (fun b _ => hf b)) (hg.congr' ?_)
  filter_upwards [hreg] with t ht
  rw [Finset.sum_comm (s := Finset.univ (α := relativeRoots B i n F))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := (G k).weighted_sum hζ h1 hx (a k t) (z k) (hz k) (f k t) (ht k)
  rw [tsum_fintype] at he
  exact he.symm

end Grouping
end Langlands.KazhdanPatterson.KPLeviClass
