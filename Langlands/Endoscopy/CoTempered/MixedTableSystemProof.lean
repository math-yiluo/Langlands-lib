import Langlands.Endoscopy.CoTempered.MixedTableSystem
import Langlands.Endoscopy.CoTempered.TableSeparationProof

/-! # The bounded family and the ranks at a split endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet MixedTableScope MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil ExactCoefficients
open scoped Classical
universe u g r i o w t v k a f s

namespace MixedTableSystem

private theorem shared {Q : Type t} {G H M : Index Q} (h : Within G H) (e : Within G M) :
    H.SameFamily M := by
  have h₁ := h.1
  have e₁ := e.1
  cases G <;> cases H <;> cases M <;> simp_all [Index.SameFamily]

private theorem trans {Q : Type t} {G H M : Index Q} (h : G.SameFamily H) (e : H.SameFamily M) :
    G.SameFamily M := by
  cases G <;> cases H <;> cases M <;> simp_all [Index.SameFamily]

private theorem identify {Q : Type t} {G H : Index Q} (h : G.SameFamily H) (e : G.degree = H.degree) :
    G = H := by
  cases G <;> cases H <;> simp_all [Index.SameFamily,Index.degree]

end MixedTableSystem
open MixedTableSystem

set_option maxHeartbeats 3200000 in
theorem mixedTableSystem : MixedTableSystemStatement.{u,g,r,i,o,w,t,v,k,a,f,s} := by
  intro scope sep V grp top L G K component pair binary B W dec E fld topE T H actual tower
    F base basis cat labels absent
  have step (M m M') (hit : H.levi M m M' ≠ none) : Within (B.index M) (B.index M') := by
    refine ⟨tower.family M m M' hit,?_⟩
    rw [tower.degree M m M' hit]
    omega
  have paired (ξ : TableOcc B) : Function.Injective (B.packet ξ.key).pairing := by
    rcases ξ with ⟨⟨J,rfl,ψ⟩,ht,_,j⟩
    exact fun _ _ he => Subtype.ext ((pair J j.property ψ ht).1 he)
  have temp (ξ : TableOcc B) : (B.Y.group ξ.code.1).ComponentTempered ξ.code.2 := by
    rcases ξ with ⟨⟨J,rfl,ψ⟩,ht,_,j⟩
    exact (((L.table J.extension).componentSubset_iff _).mp (component J j.property ψ ht).2).2 j.val
  have pres : ∀ x, B.Presents x := L.presents K
  constructor
  · intro G'
    obtain ⟨A,family,reads⟩ := scope sep T H G' actual step base basis cat pres
      (fun ξ => labels ξ.key ξ.tempered)
    refine ⟨A,actual,step,absent,family,?_,reads,temp,binary,?_⟩
    · intro φ x y hx hy hg
      obtain ⟨e,⟨X⟩⟩ := labels _ x.val.tempered
      obtain ⟨e',⟨Y⟩⟩ := labels _ y.val.tempered
      have hf := shared ((family x.val).mp x.property) ((family y.val).mp y.property)
      apply Subtype.ext
      exact (sep T.L x.val y.val cat (pres _) (pres _) X Y hf (hx.trans hy.symm)).2
        (paired x.val) (fun b d hb => hg b d (hx ▸ hb))
    · intro x y hx hy gx gy hf hp
      obtain ⟨_,⟨X⟩⟩ := labels _ hx
      obtain ⟨_,⟨Y⟩⟩ := labels _ hy
      exact TableOcc.key_of_labels x y cat (pres _) (pres _) X Y gx gy hf hp
  · intro b d M y hd hn hm hf deg z hz
    have low : 2 * 2 * H.rank b ≤ 2 * d * H.rank b :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd)
    rcases hz with rfl | hz
    · right
      omega
    obtain ⟨J,⟨J₀,h₀,h₁⟩,h₂⟩ := actual.reaches b d y 2 z hz
    change y.1 = J₀ at h₀
    subst J₀
    have rel := MixedTableSystem.trans (MixedTableSystem.trans hf (tower.family _ _ _ h₁))
      (tower.family _ _ _ h₂)
    have first := tower.degree _ _ _ h₁
    have next := tower.degree _ _ _ h₂
    by_cases e : d = 2
    · left
      apply B.unique
      exact (identify rel (by rw [e] at deg; omega)).symm
    · have large : 2 * 3 * H.rank b ≤ 2 * d * H.rank b :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      right
      omega

end Langlands.Endoscopy.CoTempered
