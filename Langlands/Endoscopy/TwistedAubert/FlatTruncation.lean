import Langlands.Endoscopy.TwistedAubert.PatchWeight
import Langlands.Endoscopy.TwistedAubert.WeightedCutoff
import Langlands.Endoscopy.TwistedAubert.AlignedRows
import Langlands.Endoscopy.TwistedAubert.ColumnPullback

/-! # Simultaneous flat truncations in the column induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric NormalizedIntertwining Induction OrbitExchange Filter
open scoped Classical

universe u v w
variable {n r : ℕ} {B M C : BlockShape n} {P : PairSizes n r}
  {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K] [Algebra K E.Carrier]
  (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1)
local notation "𝕋" => E.canonicalTopologicalData
local notation "G" => GeneralLinear n E.Carrier
local instance truncTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance truncTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
variable (hcont : Continuous c)

set_option maxHeartbeats 1600000

namespace ColumnOrbits
variable {σ : Equiv.Perm (Fin B.length)} {pairs : ColumnOrbits B σ P}
    (hi : pairs.Isolates M) (hM : M.reverse = M) (hC : C.reverse = C)
    (x : RowAssignment B C) (hx : ∀ i, x.val (σ i) = (x.val i).rev)

local notation "A" => permutation n E.Carrier x.cell.val.val
local notation "H" => C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n
include hi hM hC hx hcont

private theorem twist_fixed_orbit (a : G) (ha : quotientMap (M.parabolic E.Carrier) a ∈
    cosetOrbit (M.parabolic E.Carrier) (C.parabolic E.Carrier) A) :
    quotientMap (M.parabolic E.Carrier) (glTwist c n hc a) ∈
    cosetOrbit (M.parabolic E.Carrier) (C.parabolic E.Carrier) A := by
  rw [quotientMap_mem_cosetOrbit_iff] at ha ⊢
  obtain ⟨m,hm,q,hq,rfl⟩ := DoubleCoset.eq.mp ha
  have hh := hi.twist_correction E c hc hcont x hx hM hC
  refine DoubleCoset.eq.mpr ⟨_,twist_parabolic E c hc hM hm,_,
    (C.parabolic E.Carrier).mul_mem hh.1 (twist_parabolic E c hc hC hq),?_⟩
  rw [map_mul (glTwist c n hc),map_mul (glTwist c n hc)]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem Isolates.fixedOrbit (hn : 0 < n) (hle : B.parabolic E.Carrier ≤ M.parabolic E.Carrier)
    (O : SupportOrder 𝕋 B C) (i : Fin O.length) (he : x.cell.val = O.index i)
    (θ : G ≃ₜ* G) (hp : θ.toMulEquiv = glTwist c n hc) :
    FixedOrbit O.cells i (M.parabolic E.Carrier) H θ := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).fieldT2
  have hθ (a : G) : θ a = glTwist c n hc a := DFunLike.congr_fun hp a
  refine ⟨B.isClosed_parabolic _,C.isClosed_parabolic _,M.isClosed_parabolic _,?_,?_,
    inf_le_left,?_,?_,?_⟩
  · exact (Unnormalized.isCompact_compactOpen E n).inter_left (C.isClosed_parabolic _)
  · have he' : (C.parabolic E.Carrier).subtype ⁻¹' ((H : Subgroup G) : Set G) =
        (C.parabolic E.Carrier).subtype ⁻¹' (maximalCompact 𝕋 n : Set G) := by
      ext q
      exact ⟨fun h => h.2, fun h => ⟨q.property,h⟩⟩
    rw [he']
    exact (maximalCompactOpen 𝕋 (N := n)).isOpen.preimage continuous_subtype_val
  · intro a ha
    rw [hθ]
    exact twist_row_compact E c hc hcont hC ha
  · intro a
    rw [O.minimal,← he]
    exact hi.fixed_orbit hM E hn hle x hx a
  · intro a
    rw [O.minimal,← he,hθ,hi.fixed_orbit hM E hn hle x hx a]
    have h := twist_fixed_orbit c hc hcont hi hM hC x hx
    refine ⟨h a,fun ha => ?_⟩
    simpa only [glTwist_glTwist] using h _ ha

end ColumnOrbits

namespace GLComplex.Columns
open Aubert.ActualCutComplex
variable {Y : GLComplex.{u,v} E.canonicalTopologicalData n} (L : Y.Columns) {σ : Equiv.Perm (Fin L.shape.length)}
    (pairs : ColumnOrbits L.shape σ P)

/-- With at most one fixed column the original flag itself is a coarse model. -/
theorem coarseKernel_of_reversal (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (ho : pairs.OutsideIn) (ht : pairs.t ≤ 1) (h : L.PairedBy c hc σ)
    (hcont : Continuous c) : L.HasCoarseKernel pairs := by
  have he := ColumnOrbits.OutsideIn.reverses pairs ho ht
  have hm := pairs.symmetric_of_reversal he
  obtain ⟨U⟩ := L.kernel_of_reversal c hc hcont pairs hp ho ht h
  refine ⟨L.shape,hm,le_rfl,?_,fun y hy => (U.value_zero hn y).mpr (hy 1 (one_mem _))⟩
  intro i b a a' ha ha'
  rw [ha',ha,← pairs.pair]
  exact (DFunLike.congr_fun he _).symm

/-- On each radical point retain or discard the entire compact row translate
of a flat section. Eventually the full translate is retained. -/
def FlatTruncation (x : RowAssignment L.shape C) (z : ℂ) (a : Y.A) (y : ℕ → Y.A) : Prop :=
  ∀ u ∈ C.unipotentSubgroup E.Carrier,
    let g := (permutation n E.Carrier x.cell.val.val)⁻¹ * u
    let e := fun k : G => inducedEval (extendParameter (L.zeroChart a) (z • x.direction)) (g * k)
    let H := C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n
    (∀ᶠ j in atTop, ∀ k ∈ H, L.value (y j) (g * k) = e k) ∧
    (∀ j, (∀ k ∈ H, L.value (y j) (g * k) = e k) ∨ (∀ k ∈ H, L.value (y j) (g * k) = 0))

theorem flat_value (a : Y.A) (t : Fin L.shape.length → ℂ) (g : G) :
    inducedEval (extendParameter (L.zeroChart a) t) g = (iwasawaTwist 𝕋 L.shape t g : ℂ) •
      L.value a g := by
  rw [inducedEval_extendParameter,show (fun i => t i - (0 : Fin L.shape.length → ℂ) i) = t by
    funext i; simp]
  change _ • PiTensorProduct.map (fun i => (LinearEquiv.refl ℂ
    (L.blocks i : Type (max u v))).toLinearMap) (L.value a g) = _
  rw [show (fun i => (LinearEquiv.refl ℂ (L.blocks i : Type (max u v))).toLinearMap) =
    fun i => LinearMap.id from rfl, PiTensorProduct.map_id]
  rfl

private theorem truncation_of_patches (x : RowAssignment L.shape C) (z : ℂ) (a : Y.A)
    (y : ℕ → Y.A) (φ : G →* G) (H : Subgroup G)
    (hH : ∀ k ∈ C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n, φ k ∈ H)
    (M : Subgroup G) (S : ℕ → Finset (Set (LeftQuotient M)))
    (he : ∀ u ∈ C.unipotentSubgroup E.Carrier,
      let g := (permutation n E.Carrier x.cell.val.val)⁻¹ * u
      (∀ᶠ j in atTop, patch M H (φ g) ∈ S j) ∧
      ∀ k ∈ C.parabolic E.Carrier ⊓ maximalCompact 𝕋 n, ∀ j,
        L.value (y j) (g * k) = if patch M H (φ (g * k)) ∈ S j then
          (iwasawaTwist 𝕋 L.shape (z • x.direction) (g * k) : ℂ) • L.value a (g * k) else 0) :
    L.FlatTruncation x z a y := by
  intro u hu g e K'
  have h (k : G) (hk : k ∈ K') (j : ℕ) :
      L.value (y j) (g * k) = if patch M H (φ g) ∈ S j then e k else 0 := by
    rw [(he u hu).2 k hk j,map_mul,patch_mul _ _ (hH _ hk)]
    exact if_congr Iff.rfl (L.flat_value a _ _).symm rfl
  refine ⟨(he u hu).1.mono (fun j hj k hk => (h k hk j).trans (ite_eq_left hj)),fun j => ?_⟩
  by_cases hj : patch M H (φ g) ∈ S j
  · exact Or.inl (fun k hk => (h k hk j).trans (ite_eq_left hj))
  · exact Or.inr (fun k hk => (h k hk j).trans (ite_eq_right hj))

variable {s : Cuts n}
local notation "C₀" => Aubert.ActualCutComplex.shape s

include hcont in
/-- Actual sections and their transforms in the designated upper support
step simultaneously truncate the two flat extensions on the row radical. -/
theorem flat_truncations (hn : 0 < n) (hp : Y.θ.toMulEquiv = glTwist c n hc)
    (hk : L.HasCoarseKernel pairs) (hs : reflect s = s)
    (O : SupportOrder 𝕋 L.shape C₀) (i : Fin O.length)
    (x : RowAssignment L.shape C₀) (he : x.cell.val = O.index i)
    (hx : ∀ j, x.val (σ j) = (x.val j).rev) (z : ℂ) (a : Y.A) :
    ∃ y : ℕ → Y.A, (∀ j, y j ∈ L.sections O i.succ ∧ Y.T (y j) ∈ L.sections O i.succ) ∧
      L.FlatTruncation x z a y ∧ L.FlatTruncation x z (Y.T a) (Y.T ∘ y) := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let := (𝕋).fieldT2
  let := (𝕋).generalLinearNonarchimedean n
  let := (𝕋).generalLinearLocallyCompactSpace n
  let := (𝕋).generalLinearSigmaCompactSpace n
  let := (𝕋).generalLinearT2Space n
  let : CompactSpace (LeftQuotient (L.shape.parabolic E.Carrier)) :=
    Parabolic.parabolicQuotientCompact E 𝕋 L.shape
  obtain ⟨M,hM,hle,hi,hker⟩ := hk
  have hcuts : M.cuts ⊆ L.shape.cuts := by
    apply (blockWeyl_le_iff_cuts_subset M L.shape).mp
    intro w hw
    exact (permutation_mem_parabolic_iff E.Carrier M w).mp
      (hle ((permutation_mem_parabolic_iff E.Carrier L.shape w).mpr hw))
  have hC : (C₀).reverse = C₀ :=
    RowOrbits.symmetric (by rw [BlockShape.cuts_cutEquiv_symm]; exact hs)
  have hθ (g : G) : Y.θ g = glTwist c n hc g := DFunLike.congr_fun hp g
  have D := L.coarse_of_kernel (M.parabolic E.Carrier) hle (fun g hg => by
    rw [hθ]; exact twist_parabolic E c hc hM hg) hker
  have R := hi.fixedOrbit c hc hcont hM hC x hx hn hle O i he Y.θ hp
  obtain ⟨f,hf⟩ := hi.patch_weights E c hc hcont x hx hM hC hcuts z
  obtain ⟨S,y,hy,hy'⟩ := D.weighted_cutoffs R f a
  let A := permutation n E.Carrier x.cell.val.val
  let H := (C₀).parabolic E.Carrier ⊓ maximalCompact 𝕋 n
  have hg (u : G) (hu : u ∈ (C₀).unipotentSubgroup E.Carrier) :
      quotientMap (L.shape.parabolic E.Carrier) (A⁻¹ * u) ∈
        cosetOrbit (L.shape.parabolic E.Carrier) ((C₀).parabolic E.Carrier)
          (O.cells.representative i) := by
    rw [O.minimal,← he]
    exact ⟨⟨u,(C₀).unipotentSubgroup_le_parabolic _ hu⟩,rfl⟩
  have hg' (u : G) (hu : u ∈ (C₀).unipotentSubgroup E.Carrier) (k : G) (hk : k ∈ H) :
      quotientMap (L.shape.parabolic E.Carrier) (A⁻¹ * u * k) ∈
        cosetOrbit (L.shape.parabolic E.Carrier) ((C₀).parabolic E.Carrier)
          (O.cells.representative i) := by
    rw [O.minimal,← he,mul_assoc]
    exact ⟨⟨u * k,((C₀).parabolic E.Carrier).mul_mem
      ((C₀).unipotentSubgroup_le_parabolic _ hu) hk.1⟩,rfl⟩
  refine ⟨y,fun j => hy j,?_,?_⟩
  · apply L.truncation_of_patches x z a y Y.θ.toMonoidHom H R.twist (M.parabolic E.Carrier) S
    intro u hu g
    refine ⟨(hy' _ (hg u hu)).1.mono (fun _ h => h.1),?_⟩
    intro k hk j
    have hv : f (patch (M.parabolic E.Carrier) H (Y.θ (g*k))) =
        (iwasawaTwist 𝕋 L.shape (z • x.direction) (g*k) : ℂ) := by
      rw [hθ]; exact (hf u hu k hk).1
    rw [← hv]
    exact ((hy' _ (hg' u hu k hk)).2 j).1
  · apply L.truncation_of_patches x z (Y.T a) (Y.T ∘ y) (MonoidHom.id G) H
      (fun _ h => h) (M.parabolic E.Carrier) S
    intro u hu g
    refine ⟨(hy' _ (hg u hu)).1.mono (fun _ h => h.2),?_⟩
    intro k hk j
    have hv : f (patch (M.parabolic E.Carrier) H (g*k)) =
        (iwasawaTwist 𝕋 L.shape (z • x.direction) (g*k) : ℂ) := (hf u hu k hk).2
    rw [← hv]
    exact ((hy' _ (hg' u hu k hk)).2 j).2

end GLComplex.Columns
end Langlands.Endoscopy.TwistedAubert
