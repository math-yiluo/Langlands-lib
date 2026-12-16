import Langlands.Endoscopy.Packet.CoTempered
import Langlands.Endoscopy.Parameter.SignedCrossProduct
import Langlands.Endoscopy.Parameter.SwapInvolution

/-! # Co-tempered packet signs from infinitesimal Weil constituents -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor
open scoped Classical
universe u v w r r'
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m n t : ℕ}
    {d : Fin t → ℕ} (Y : ∀ i, AClass nonarchimedean (weilSubgroup F E) (d i))
    (hd : ∀ i, 0 < d i)

private abbrev SizedClass (F : PadicField.{u} p) (E : Extension F) :=
  Σ k : ℕ, AClass nonarchimedean (weilSubgroup F E) k

/-- The occurrence presentation given by equality of the positive-dimensional
GL Arthur classes, with dimension included in the equality. -/
def arthurFamily : GoodFamily (Fin t) where
  dim := d
  pos := hd
  iso := Setoid.ker (fun i => (⟨d i, Y i⟩ : SizedClass F E))
  dim_eq h := congrArg Sigma.fst h

theorem arthurFamily_swap : arthurFamily (d := d) (fun i => swapClass (Y i)) hd =
    arthurFamily Y hd := by
  let f : SizedClass F E → SizedClass F E := fun C => ⟨C.1, swapClass C.2⟩
  have hf : Function.Involutive f := by
    rintro ⟨k,C⟩
    exact congrArg (Sigma.mk k) (swapInvolution (weilSubgroup F E) k C)
  have he : (arthurFamily (d := d) (fun i => swapClass (Y i)) hd).iso =
      (arthurFamily Y hd).iso := by
    ext i j
    exact hf.injective.eq_iff (a := (⟨d i,Y i⟩ : SizedClass F E)) (b := ⟨d j,Y j⟩)
  unfold arthurFamily at he ⊢
  dsimp only at he
  congr 1

theorem arthurFamily_constituents (i j : Fin t) (h : (arthurFamily Y hd).iso.r i j) :
    infinitesimalClasses (Y i) = infinitesimalClasses (Y j) :=
  congrArg (fun C : SizedClass F E => infinitesimalClasses C.2) h

variable (s : QuadraticWeilLift F E) {Irr : Type r} {Irr' : Type r'}
    (P : PairedPacket.{r,0,w} Irr (arthurFamily Y hd).Full) (dual : Irr → Irr')

/-- Apply the packet construction with the actual infinitesimal constituents and
the conjugate-dual involution on the quadratic Weil subgroup. -/
def infinitesimalPacket : PairedPacket.{r',0,w} Irr' (arthurFamily Y hd).Full :=
  (arthurFamily Y hd).coTemperedPacket s.conjugateDual (fun i => infinitesimalClasses (Y i))
    (arthurFamily_constituents Y hd) P dual

theorem infinitesimalPacket_lift (s' : QuadraticWeilLift F E) :
    infinitesimalPacket Y hd s P dual = infinitesimalPacket Y hd s' P dual := by
  unfold infinitesimalPacket
  rw [s.conjugateDual_lift s']

variable (b : Fin m ⊕ Fin n ≃ Fin t) (x : A (Fin t))
    (hx : ∀ i, x (b (.inl i)) = 0) (hy : ∀ j, x (b (.inr j)) = 1)

include hx hy in
theorem infinitesimalPacket_pairing (i : P.Occ) :
    (infinitesimalPacket Y hd s P dual).pairing i ((arthurFamily Y hd).centralRelations.mkQ x) =
      (-1 : ℂ) ^ (s.pairOverlap Y b).card * P.pairing i ((arthurFamily Y hd).centralRelations.mkQ x) := by
  unfold infinitesimalPacket
  rw [GoodFamily.coTemperedPacket_pairing _ _ _ _ P dual b x hx hy i]
  congr 3
  ext a
  simp only [QuadraticWeilLift.pairOverlap, Finset.mem_inter]

include hx hy in
theorem infinitesimalPacket_ratio {a : ℂ}
    (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a) (i : P.Occ) :
    (infinitesimalPacket Y hd s P dual).pairing i ((arthurFamily Y hd).centralRelations.mkQ x) /
      P.pairing i ((arthurFamily Y hd).centralRelations.mkQ x) =
      (-1 : ℂ) ^ ((s.infinitesimalPairs Y : ℤ) -
        s.infinitesimalPairs (d := fun i => d (b (.inl i))) (fun i => Y (b (.inl i))) -
        s.infinitesimalPairs (d := fun i => d (b (.inr i))) (fun i => Y (b (.inr i)))) := by
  rw [infinitesimalPacket_pairing Y hd s P dual b x hx hy,
    mul_div_cancel_right₀ _ (AddChar.val_isUnit _ _).ne_zero, s.infinitesimalPairs_split Y b hp]
  push_cast
  rw [show ∀ l r c : ℤ, l + r + c - l - r = c from fun _ _ _ => by ring, zpow_natCast]

include hx hy in
theorem infinitesimalPacket_continuation (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {a : ℂ} (hp : ∀ i, ∃ A, aClassOf A = Y i ∧ HasParity s.aData A.val a)
    (ht : ∀ i, TemperedAClass (Y i)) (i : P.Occ) :
    ExtendsAtZero (s.signedCrossProduct.{u,v} ψ μ Y b)
      ((infinitesimalPacket Y hd s P dual).pairing i ((arthurFamily Y hd).centralRelations.mkQ x) /
        P.pairing i ((arthurFamily Y hd).centralRelations.mkQ x)) := by
  rw [infinitesimalPacket_pairing Y hd s P dual b x hx hy,
    mul_div_cancel_right₀ _ (AddChar.val_isUnit _ _).ne_zero]
  exact s.signedCrossProduct_tempered ψ μ Y b hp ht

end Langlands.Endoscopy.Packet
