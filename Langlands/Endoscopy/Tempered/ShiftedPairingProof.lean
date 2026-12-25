import Langlands.Endoscopy.Tempered.ShiftedPairingStatement
import Langlands.Endoscopy.Tempered.SectionPairingProof

/-! # The residual shift of a paired extension

Composing an extension for `θ` with `π ε`, for an involution `ε` fixed by `θ`, gives an
extension for `Int(ε) ∘ θ`; finite order of the original operator passes to the product.
In a signed presentation the representative of a word fixes `(1, ε)`, and the finite paired
action of the extension on the inducing representation comes from `sectionPairing`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable

universe m v k u w i g r o a

private theorem shiftExtension {M : Type m} [Group M] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ M V) (θ : M ≃* M) (ε : M)
    (hθ : θ ε = ε) (he : ε ^ 2 = 1)
    (A : Representation.Equiv (π.comp θ.symm.toMonoidHom) π) (D : FinitePairedAction.{v,k} A.toLinearMap) :
    ∃ B : Extension (θ.trans (MulAut.conj ε)) π,
      B.toLinearMap = (π ε).comp A.toLinearMap ∧
      Nonempty (FinitePairedAction.{v,v} B.toLinearMap) := by
  have ha (m : M) (z : V) : A.toLinearMap (π m z) = π (θ m) (A.toLinearMap z) := by
    have h := LinearMap.congr_fun (A.isIntertwining' (θ m)) z
    change A.toLinearMap (π (θ.symm (θ m)) z) = _ at h
    rw [θ.symm_apply_apply] at h
    exact h
  have hinv : Function.Involutive (π ε) := fun z => by
    rw [← Module.End.mul_apply, ← map_mul, ← pow_two, he, map_one, Module.End.one_apply]
  let e := LinearEquiv.ofBijective (π ε) hinv.bijective
  let B : Extension (θ.trans (MulAut.conj ε)) π :=
    Representation.Equiv.mk (A.toLinearEquiv.trans e) (fun m => by
      ext z
      change π ε (A.toLinearMap (π m z)) =
        π (ε * θ m * ε⁻¹) (π ε (A.toLinearMap z))
      rw [ha, ← Module.End.mul_apply, ← Module.End.mul_apply (π (ε * θ m * ε⁻¹)) (π ε),
        ← map_mul, ← map_mul, inv_mul_cancel_right])
  have hε : IsOfFinOrder (π ε) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by rw [← map_pow, he, map_one]⟩
  have hA : IsOfFinOrder A.toLinearMap := by
    let _ := D.group
    obtain ⟨n, hn, hpow⟩ := D.finite.exists_pow_eq_one
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    rw [D.value, smul_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, hpow,
      map_one, map_one, Units.val_one, one_smul]
  have hc : Commute (π ε) A.toLinearMap := by
    apply LinearMap.ext
    intro z
    rw [Module.End.mul_apply, Module.End.mul_apply, ha, hθ]
  have hB : IsOfFinOrder B.toLinearMap := hc.isOfFinOrder_mul hε hA
  refine ⟨B, rfl, ⟨{
    W := (Module.End ℂ V)ˣ
    a := hB.unit
    finite := Units.isOfFinOrder_val.mp hB
    act := Units.coeHom _
    pair := 1
    value := ?_ }⟩⟩
  simp only [MonoidHom.one_apply, Units.val_one, one_smul]
  rfl

private theorem signedEntryOne {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (θ : ∀ i, MulAut (H i)) {i j : I} (h : i = j) (e : ZMod 2) :
    SignedTensor.entry (fun a => ⇑(θ a)) h e 1 = 1 := by
  subst j
  simp [SignedTensor.entry, flipBy]

/-- Both clauses of `ShiftedPairingStatement`: the shift of an extension by a fixed
involution, and its specialization to `R.shifted` on the full inducing representation. -/
theorem shiftedPairing : ShiftedPairingStatement.{m,v,k,u,w,i,g,r,o,a} := by
  refine ⟨@shiftExtension.{m,v,k}, ?_⟩
  intro W _ _ K B D R x _ p U c hl hL hT z ε hc θ
  have hm : θ (1, ε) = (1, ε) := by
    change (R.lift p z.toWeyl).act (1, ε) = _
    rw [hl]
    exact Prod.ext (funext fun j => signedEntryOne U.θ _ _) rfl
  have he : ε ^ 2 = 1 := by
    rcases hc with ⟨-, rfl⟩ | ⟨-, -, -, -, -, e, -, -, he, rfl⟩
    · exact one_pow _
    split
    · exact one_pow _
    · exact he
  obtain ⟨hfin⟩ := (sectionPairing.{i,g,r,u,v,w,i,o,a}.2 R p c hL hT).2 z
  exact shiftExtension (R.linear.inducing p c) θ (1, ε) hm
    (Prod.ext (one_pow _) he) (R.op p z c).extension hfin

end Langlands.Endoscopy.Tempered
