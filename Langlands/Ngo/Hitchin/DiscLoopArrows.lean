import Langlands.Ngo.Hitchin.DiscAction

/-! # Diagonal arrows in discrete local coordinates -/

noncomputable section
universe u v w
open CategoryTheory

namespace Langlands.Ngo.Hitchin.DiscProduct.FramedAction

open DiscFrames

variable {Y Z T U C : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
  [Category.{u} T] [Category.{u} U] [Category.{u} C]
  {r : T ⥤ U} {A : Z} {P : U} {t : Y × T ⥤ T}
  {ι : Type u} {V W : ι → Type (u+1)}
  [∀ i, Category.{u} (V i)] [∀ i, Category.{u} (W i)]
  {L : ∀ i, Z ⥤ W i} {D : ∀ i, V i ⥤ W i}
  (e : Y ≌ Patches L D) (d : C ≌ StructuredArrow P r)
  (B : FramedAction (onOpen e) r A P t)
  {I : Type v} {J : Type w}
  (ℓ : Modifications L D A ≌ Discrete I) (m : C ≌ Discrete J)
  (sm : I → J → J)
  (hs : ∀ l c, sm (ℓ.functor.obj l).as (m.functor.obj c).as =
    (m.functor.obj ((act e d B).obj (l, c))).as)
  (x y : J) (R : Y)

/-- A translating point carrying the first local label to the second, with
an identification of its global gluing with the specified difference. -/
abbrev DiscreteArrows (g : I → Y) :=
  Σ z : {z : I // sm z x = y}, g z.val ≅ R

local notation "M₀" => m.inverse.obj (Discrete.mk x)
local notation "N₀" => m.inverse.obj (Discrete.mk y)
local notation "g₀" => fun i : I => Functor.obj (DiscFrames.glue e A) (ℓ.inverse.obj (Discrete.mk i))

private lemma label {H : Type*} [Category* H] {K : Type*}
    (a : H ≌ Discrete K) (k : K) : (a.functor.obj (a.inverse.obj ⟨k⟩)).as = k :=
  Discrete.eq_of_hom (a.counitIso.app ⟨k⟩).hom

private def fromDiscrete (p : DiscreteArrows sm x y R g₀) :
    Representative e d B M₀ N₀ R where
  source := ⟨ℓ.inverse.obj ⟨p.1.val⟩, p.2⟩
  arrow := m.functor.preimage (eqToHom (by
    apply Discrete.ext
    rw [← hs, label, label, label]
    exact p.1.property))

variable [IsGroupoid Z] [IsGroupoid U]

/-- In discrete coordinates no further changes of representative need to
be divided out. The global comparison is retained as an isomorphism. -/
def discreteArrowsEquiv : DiscreteArrows sm x y R g₀ ≃
    Quotient (Representative.changes e d B M₀ N₀ R) := by
  refine Equiv.ofBijective
    (fun p => Quotient.mk _ (fromDiscrete e d B ℓ m sm hs x y R p)) ⟨?_, ?_⟩
  · rintro ⟨z, a⟩ ⟨w, b⟩ h
    obtain ⟨f, hf, _⟩ := Quotient.exact h
    change ℓ.inverse.obj ⟨z.val⟩ ⟶ ℓ.inverse.obj ⟨w.val⟩ at f
    have ez : z = w := Subtype.ext (((label ℓ z.val).symm.trans
      (Discrete.eq_of_hom (ℓ.functor.map f))).trans (label ℓ w.val))
    subst w
    change (DiscFrames.glue e A).map f ≫ b.hom = a.hom at hf
    have ef : f = 𝟙 _ := ℓ.functor.map_injective (Subsingleton.elim _ _)
    rw [ef, (DiscFrames.glue e A).map_id, Category.id_comp] at hf
    exact congrArg (Sigma.mk z) (Iso.ext hf.symm)
  · intro v
    refine Quotient.inductionOn v ?_
    intro p
    have hz : sm (ℓ.functor.obj p.source.mods).as x = y := by
      have h := (hs p.source.mods M₀).trans (Discrete.eq_of_hom (m.functor.map p.arrow))
      rw [label, label] at h
      exact h
    let i := (ℓ.unitIso.app p.source.mods).symm
    refine ⟨⟨⟨_, hz⟩, (DiscFrames.glue e A).mapIso i ≪≫ p.source.compare⟩,
      Quotient.sound ⟨i.hom, rfl, ?_⟩⟩
    exact m.functor.map_injective (Subsingleton.elim _ _)

end Langlands.Ngo.Hitchin.DiscProduct.FramedAction
