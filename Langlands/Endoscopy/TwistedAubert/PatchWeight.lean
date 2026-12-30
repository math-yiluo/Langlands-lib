import Langlands.Endoscopy.TwistedAubert.RowTwist
import Langlands.Endoscopy.TwistedAubert.OrbitPatches
import Langlands.Representation.NormalizedIntertwining.UnnormalizedGroupData

/-! # Flat weights on coarse flag patches -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric NormalizedIntertwining TwistedGL Induction OrbitExchange
open scoped Classical

universe u v
variable {n r : ℕ} {B M C : BlockShape n} {P : PairSizes n r}
  {σ : Equiv.Perm (Fin B.length)} {L : ColumnOrbits B σ P}
  {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "𝕋" => F.canonicalTopologicalData
local notation "G" => GeneralLinear n F.Carrier

set_option maxHeartbeats 1200000

/-- Elements of the row parabolic with integral invertible Levi blocks. -/
def integralRows (C : BlockShape n) : Subgroup (GeneralLinear n F.Carrier) where
  carrier := {g | ∃ h : g ∈ C.parabolic F.Carrier,
    ∀ i, C.leviProjection F.Carrier ⟨g,h⟩ i ∈ maximalCompact 𝕋 (C.size i)}
  one_mem' := by
    refine ⟨(C.parabolic F.Carrier).one_mem,fun i => ?_⟩
    change C.leviProjection F.Carrier 1 i ∈ _
    rw [map_one]
    exact (maximalCompact 𝕋 (C.size i)).one_mem
  mul_mem' := by
    rintro a b ⟨ha,h⟩ ⟨hb,h'⟩
    refine ⟨(C.parabolic F.Carrier).mul_mem ha hb,fun i => ?_⟩
    change C.leviProjection F.Carrier (⟨a,ha⟩ * ⟨b,hb⟩) i ∈ _
    rw [map_mul]
    exact (maximalCompact 𝕋 (C.size i)).mul_mem (h i) (h' i)
  inv_mem' := by
    rintro a ⟨ha,h⟩
    refine ⟨(C.parabolic F.Carrier).inv_mem ha,fun i => ?_⟩
    change C.leviProjection F.Carrier (⟨a,ha⟩ : C.parabolic F.Carrier)⁻¹ i ∈ _
    rw [map_inv]
    exact (maximalCompact 𝕋 (C.size i)).inv_mem (h i)

theorem compact_le_integralRows (C : BlockShape n) :
    C.parabolic F.Carrier ⊓ maximalCompact 𝕋 n ≤ integralRows F C := fun g hg =>
  ⟨hg.1,leviProjection_mem_integralSubgroup ⟨g,hg.1⟩ hg.2⟩

theorem radical_le_integralRows (C : BlockShape n) :
    C.unipotentSubgroup F.Carrier ≤ integralRows F C := by
  rintro _ ⟨q,hq,rfl⟩
  refine ⟨q.property,fun i => ?_⟩
  change C.leviProjection F.Carrier q i ∈ _
  rw [show C.leviProjection F.Carrier q = 1 from hq]
  exact (maximalCompact 𝕋 (C.size i)).one_mem

private theorem integralRows_entry {q : G} (h : q ∈ integralRows F C)
    {i j : Fin n} (he : blockIndex C i = blockIndex C j) : q i j ∈ (𝕋).Integers := by
  obtain ⟨h',h⟩ := h
  let l := blockIndex C j
  obtain ⟨a,ha⟩ := exists_index_of_blockIndex_eq C he
  have hi := h l
  rw [GeneralLinearGroup.mem_integralSubgroup] at hi
  have t := hi.1 a (C.indexEquiv.symm j).2
  change q (C.index (blockIndex C j) a) (C.index (blockIndex C j) (C.indexEquiv.symm j).2) ∈ _ at t
  rwa [ha,index_blockIndex] at t

private theorem parabolicTwist_of_integralRows (d : Fin M.length → ℂ)
    (q : M.parabolic F.Carrier) (hq : q.val ∈ integralRows F M) :
    parabolicTwist 𝕋 M d q = 1 := by
  obtain ⟨_,h⟩ := hq
  change (∏ i, (𝕋).determinantComplexPower (M.size i) (d i)
    (M.leviProjection F.Carrier q i)) = 1
  refine Finset.prod_eq_one fun i _ => ?_
  apply Units.ext
  rw [(𝕋).determinantComplexPower_apply,determinantNorm_eq_one_of_mem_integralSubgroup _ (h i)]
  simp

variable (w : Equiv.Perm (Fin n))
local notation "W" => permutation n F.Carrier w

private theorem integralRows_of_conjugate
    (hw : ∀ i j, blockIndex M i = blockIndex M j → blockIndex C (w i) = blockIndex C (w j))
    (q : M.parabolic F.Carrier) (h : W * q.val * W⁻¹ ∈ integralRows F C) :
    q.val ∈ integralRows F M := by
  have aux (a : M.parabolic F.Carrier) (ha : W * a.val * W⁻¹ ∈ integralRows F C)
      (i : Fin M.length) (j k : Fin (M.size i)) :
      M.leviProjection F.Carrier a i j k ∈ (𝕋).Integers := by
    have t := integralRows_entry F ha
      (hw (M.index i j) (M.index i k) (by rw [blockIndex_index,blockIndex_index]))
    rw [permutation_conjugate_entry,Equiv.Perm.inv_def,Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at t
    exact t
  refine ⟨q.property,fun i => ?_⟩
  change M.leviProjection F.Carrier q i ∈ maximalCompact 𝕋 (M.size i)
  rw [GeneralLinearGroup.mem_integralSubgroup]
  refine ⟨aux q h i,?_⟩
  rw [show (M.leviProjection F.Carrier q i)⁻¹ = M.leviProjection F.Carrier q⁻¹ i by
    rw [map_inv]; rfl]
  apply aux
  simpa only [mul_inv_rev,inv_inv,mul_assoc,Subgroup.coe_inv] using (integralRows F C).inv_mem h

/-- The coarse Iwasawa weight agrees on patch representatives with integral
row Levi component, provided every coarse block maps into a single row. -/
theorem patch_weight_eq
    (hw : ∀ i j, blockIndex M i = blockIndex M j → blockIndex C (w i) = blockIndex C (w j))
    (d : Fin M.length → ℂ) {a b : G} (ha : W * a ∈ integralRows F C)
    (hb : W * b ∈ integralRows F C)
    (he : patch (M.parabolic F.Carrier) (C.parabolic F.Carrier ⊓ maximalCompact 𝕋 n) a =
      patch (M.parabolic F.Carrier) (C.parabolic F.Carrier ⊓ maximalCompact 𝕋 n) b) :
    iwasawaTwist 𝕋 M d a = iwasawaTwist 𝕋 M d b := by
  obtain ⟨h,hh,he'⟩ := he ▸ mem_patch (M.parabolic F.Carrier)
    (C.parabolic F.Carrier ⊓ maximalCompact 𝕋 n) a
  have hm : a * (b*h)⁻¹ ∈ M.parabolic F.Carrier :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he')
  let q : M.parabolic F.Carrier := ⟨_,hm⟩
  have hq : W * q.val * W⁻¹ ∈ integralRows F C := by
    have h' := (integralRows F C).mul_mem ha ((integralRows F C).inv_mem
      ((integralRows F C).mul_mem hb (compact_le_integralRows F C hh)))
    simpa only [q,mul_inv_rev,mul_assoc] using h'
  have eq : q.val * (b*h) = a := inv_mul_cancel_right _ _
  rw [← eq,iwasawaTwist_parabolic_mul d q,parabolicTwist_of_integralRows F d q
    (integralRows_of_conjugate F w hw q hq),one_mul,iwasawaTwist_mul_maximalCompact d b hh.2]

section Twist
variable {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
    (hc : c * c = 1) (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (x : RowAssignment B C) (hx : ∀ i, x.val (σ i) = (x.val i).rev)
    (hi : L.Isolates M) (hM : M.reverse = M) (hC : C.reverse = C)

local notation "H" => C.parabolic F.Carrier ⊓ maximalCompact 𝕋 n
local notation "A" => permutation n F.Carrier x.cell.val.val

theorem twist_parabolic (h : M.reverse = M) {a : G} (ha : a ∈ M.parabolic F.Carrier) :
    glTwist c n hc a ∈ M.parabolic F.Carrier := by
  have he := glTwist_map_parabolic c hc M
  rw [h] at he
  rw [← he]
  exact ⟨a,ha,rfl⟩

include hcont hC

theorem twist_row_compact {a : G} (ha : a ∈ H) : glTwist c n hc a ∈ H :=
  ⟨twist_parabolic F c hc hC ha.1, glTwist_mem_maximalCompact F c hc hcont ha.2⟩

include hx hi hM

/-- The discrepancy between the sorting representative and its pinned image
is a compact element of the row parabolic on the right. -/
theorem ColumnOrbits.Isolates.twist_correction :
    A * glTwist c n hc A⁻¹ ∈ H := by
  have hk : A ∈ maximalCompact 𝕋 n := Unnormalized.permutation_mem_compactOpen F _
  refine ⟨?_,(maximalCompact 𝕋 n).mul_mem hk
    (glTwist_mem_maximalCompact F c hc hcont ((maximalCompact 𝕋 n).inv_mem hk))⟩
  apply (mem_parabolic_iff_blockIndex _ C _).mpr
  intro a b h
  rw [permutation_mul_entry,glTwist_entry,inv_inv,permutation_entry]
  have hn : x.cell.val.val (x.cell.val.val⁻¹ a).rev ≠ b.rev := by
    intro he
    have he' := congrArg (blockIndex C) he
    rw [x.cell_label,hi.reflected_label hM x hx,← x.cell_label,Equiv.Perm.inv_def,
      Equiv.apply_symm_apply,RowOrbits.block_rev hC] at he'
    exact h.ne (Fin.rev_injective he'.symm)
  rw [ite_eq_right hn,map_zero,mul_zero]

/-- One function of the patch evaluates to the desired flat weight on both
the ordinary flag and the twisted flag along the integration domain. -/
theorem ColumnOrbits.Isolates.patch_weights (hcuts : M.cuts ⊆ B.cuts) (z : ℂ) :
    ∃ f : Set (LeftQuotient (M.parabolic F.Carrier)) → ℂ,
      ∀ u ∈ C.unipotentSubgroup F.Carrier, ∀ k ∈ H,
        let g := A⁻¹ * u * k
        f (patch (M.parabolic F.Carrier) H (glTwist c n hc g)) =
          (iwasawaTwist 𝕋 B (z • x.direction) g : ℂ) ∧
        f (patch (M.parabolic F.Carrier) H g) =
          (iwasawaTwist 𝕋 B (z • x.direction) g : ℂ) := by
  obtain ⟨d,hd,he⟩ := hi.coarse_parameter F hM hcuts x hx z
  let p := patch (M.parabolic F.Carrier) H
  have hw (i j : Fin n) (h : blockIndex M i = blockIndex M j) :
      blockIndex C (x.cell.val.val i) = blockIndex C (x.cell.val.val j) := by
    rw [x.cell_label,x.cell_label]
    exact hi.fixed_label hM x hx j i h
  have hf (S : Set (LeftQuotient (M.parabolic F.Carrier))) :
      ∃ t : ℂ, ∀ g : G, A * g ∈ integralRows F C → p g = S →
        t = (iwasawaTwist 𝕋 M d g : ℂ) := by
    by_cases h : ∃ g : G, A * g ∈ integralRows F C ∧ p g = S
    · obtain ⟨g,hg,rfl⟩ := h
      exact ⟨_,fun b hb eb => congrArg Units.val (patch_weight_eq F x.cell.val.val hw d hg hb eb.symm)⟩
    · exact ⟨0,fun g hg eg => (h ⟨g,hg,eg⟩).elim⟩
  choose f hf using hf
  refine ⟨f,?_⟩
  intro u hu k hk g
  have ho : A * g ∈ integralRows F C := by
    simp only [g,mul_assoc,mul_inv_cancel_left]
    exact (integralRows F C).mul_mem (radical_le_integralRows F C hu) (compact_le_integralRows F C hk)
  have ht : A * glTwist c n hc g ∈ integralRows F C := by
    have htu : glTwist c n hc u ∈ C.unipotentSubgroup F.Carrier := by
      have ht := glTwist_map_unipotentSubgroup c hc C
      rw [hC] at ht
      rw [← ht]
      exact ⟨u,hu,rfl⟩
    have corr := hi.twist_correction F c hc hcont x hx hM hC
    dsimp only [g]
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc]
    exact (integralRows F C).mul_mem ((integralRows F C).mul_mem
      (compact_le_integralRows F C corr) (radical_le_integralRows F C htu))
      (compact_le_integralRows F C (twist_row_compact F c hc hcont hC hk))
  rw [he g]
  exact ⟨(hf _ _ ht rfl).trans (congrArg Units.val (iwasawaTwist_fixed F c hc hcont hM d hd g)),
    hf _ _ ho rfl⟩

end Twist

end Langlands.Endoscopy.TwistedAubert
