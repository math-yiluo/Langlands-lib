import Langlands.Endoscopy.Classification.LateAssembly
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Restricting characters to isolated pairs of global blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
universe u v w i g r o e

namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- Equality of the two coordinates is necessary for a vector to vanish
in the local full quotient when both parents have an isolated constituent. -/
theorem isolated_eq {a b : s.Index} (ha : P.Isolated a) (hb : P.Isolated b)
    (x : A s.Index) (hx : P.localization.full (s.family.centralRelations.mkQ x) = 0) :
    x a = x b := by
  obtain ⟨j,rfl,hj⟩ := ha
  obtain ⟨l,rfl,hl⟩ := hb
  let coord := LinearMap.proj (R := ZMod 2) (φ := fun _ : (P.table.P P.key).I => ZMod 2)
  let t := coord j - coord l
  have h : P.localization.family.centralRelations ≤ LinearMap.ker t := by
    apply P.localization.family.descends
    · intro m n hmn
      have he (q : (P.table.P P.key).I)
          (hq : ∀ p, P.localization.family.iso.r q p → q = p) : e m q = e n q := by
        have iff : q = m ↔ q = n := by
          constructor
          · rintro rfl
            exact hq _ hmn
          · rintro rfl
            exact hq _ (P.localization.family.iso.iseqv.symm hmn)
        simp only [e, iff]
      change e m j - e m l = e n j - e n l
      rw [he j hj, he l hl]
    · exact sub_self (1 : ZMod 2)
  rw [Localization.full_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  exact sub_eq_zero.mp (show t (P.localization.replicate x) = 0 from h hx)

end AuxiliaryPlace

namespace PacketTable.SimpleLifts.Places
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

/-- Simultaneous localization into the full local quotients. -/
def restriction : D.blocks.family.Full →ₗ[ZMod 2] (∀ v, (T.aux v).localization.family.Full) :=
  LinearMap.pi fun v => (T.aux v).localization.full

theorem ker_restriction : LinearMap.ker T.restriction = ⊥ := by
  apply LinearMap.ker_eq_bot'.mpr
  intro y
  obtain ⟨a,rfl⟩ := D.blocks.family.centralRelations.mkQ_surjective y
  intro hy
  have hc : a = a (D.index D.first) • z _ := by
    funext q
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp (show q.val ∈ Finset.univ.image D.entry from q.property)
    rw [← show D.index j = q from Subtype.ext he]
    simp only [Pi.smul_apply, z, smul_eq_mul, mul_one]
    by_cases hj : j = D.first
    · rw [hj]
    obtain ⟨S,hs,hv⟩ := T.isolated j hj
    have : Nonempty (B.P x).I := ⟨D.first⟩
    have hn : 1 < 2 ^ Fintype.card (B.P x).I := one_lt_pow₀ (by decide) Fintype.card_pos.ne'
    obtain ⟨v,hm⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    exact (T.aux v).isolated_eq (hv v hm).2 (hv v hm).1 a (congrFun hy v)
  rw [hc, map_smul, D.blocks.family.central_zero, smul_zero]

private theorem char_sum {H : Type*} [AddCommGroup H] (χ : AddChar H ℂ)
    {V : Type*} (s : Finset V) (f : V → H) : ∏ v ∈ s, χ (f v) = χ (∑ v ∈ s, f v) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s hv ih => rw [Finset.prod_insert hv, Finset.sum_insert hv, ih, AddChar.map_add_eq_mul]

/-- Split an arbitrary global character as a product of pullbacks from the
full quotients, using only one common isolating place per pair. -/
theorem split_character (χ : AddChar D.blocks.family.Full ℂ) :
    ∃ φ : ∀ v, AddChar (T.aux v).localization.family.Full ℂ,
      (∏ v, (φ v).compAddMonoidHom (T.aux v).localization.full.toAddMonoidHom) = χ := by
  obtain ⟨L,hL⟩ := T.restriction.exists_leftInverse_of_injective T.ker_restriction
  refine ⟨fun v => χ.compAddMonoidHom (L.comp (LinearMap.single (ZMod 2) _ v)).toAddMonoidHom, ?_⟩
  ext y
  rw [AddChar.prod_apply]
  change (∏ v, χ (L (Pi.single v (T.restriction y v)))) = χ y
  rw [char_sum, ← map_sum, LinearMap.sum_single_apply]
  exact congrArg χ (LinearMap.congr_fun hL y)

end PacketTable.SimpleLifts.Places
end Langlands.Endoscopy.Classification
