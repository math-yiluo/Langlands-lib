import Langlands.Ngo.Hitchin.DeckSheets

/-! # The norm in character coordinates over a normalized split cover -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj
universe u v w d e f r s

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open MarkedModification

variable {G : Type v} [Group G] {I : Type w} [Fintype I]
  {L : Type d} {M : Type e} [AddCommGroup M]

namespace UnitRestriction

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p))
  {U V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)

/-- Evaluation on a translated sheet commutes with every restriction. -/
theorem deckValue_restrict (a : U ⟶ V) (g : G) (y : V ⟶ J.X) :
    E.sheetValue (deckSheet σ (V := U) (l := a.left ≫ l)
      (by rw [Category.assoc, hl, Over.w]) g) (a ≫ y) =
    Units.map a.left.appTop.hom.toMonoidHom (E.sheetValue (deckSheet σ hl g) y) := by
  simp only [sheetValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.natural]
  apply Units.ext
  change (deckSheet σ (V := U) (l := a.left ≫ l) (by rw [Category.assoc, hl, Over.w]) g ≫
    ((Over.pullback p).map a).left).appTop (E.points V y : Γ(((Over.pullback p).obj V).left, ⊤)) =
    (a.left ≫ deckSheet σ hl g).appTop (E.points V y : Γ(((Over.pullback p).obj V).left, ⊤))
  rw [deckSheet_restrict]

variable [Fintype G] {N : Type f} [AddCommGroup N] (D : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (R : RootDatum L M N) (ρ : Representation ℤ G N)

/-- The product of the translates of a torus section on the cover,
evaluated above `l`. This is a homomorphism to the split torus on `V`. -/
def deckNorm : (V ⟶ K.X) →* (Multiplicative M →* Γ(V.left, ⊤)ˣ) :=
  MonoidHom.mk' (fun y => MonoidHom.mk' (fun χ =>
    ∏ g : G, ∏ i : I, E.sheetValue (deckSheet σ hl g)
      (y ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom) ^ R.toPerfPair χ.toAdd (ρ g (b i)))
      (by
        intro χ ψ
        simp only [toAdd_mul, map_add, LinearMap.add_apply, zpow_add, Finset.prod_mul_distrib]))
    (by
      intro y z
      apply MonoidHom.ext
      intro χ
      simp only [MonoidHom.mk'_apply, MonoidHom.mul_apply, MonObj.mul_comp, map_mul,
        mul_zpow, Finset.prod_mul_distrib])

theorem deckNorm_apply (y : V ⟶ K.X) (χ : M) :
    E.deckNorm σ hl D b R ρ y (Multiplicative.ofAdd χ) =
      ∏ g : G, ∏ i : I, E.sheetValue (deckSheet σ hl g)
        (y ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom) ^ R.toPerfPair χ (ρ g (b i)) := rfl

theorem deckNorm_restrict (a : U ⟶ V) (y : V ⟶ K.X) (χ : M) :
    E.deckNorm σ (V := U) (l := a.left ≫ l) (by rw [Category.assoc, hl, Over.w])
      D b R ρ (a ≫ y) (Multiplicative.ofAdd χ) =
    Units.map a.left.appTop.hom.toMonoidHom (E.deckNorm σ hl D b R ρ y (Multiplicative.ofAdd χ)) := by
  simp only [deckNorm_apply, map_prod, map_zpow, Category.assoc]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun i _ => ?_
  rw [E.deckValue_restrict σ hl a]


/-- Moving the frame by `k` transports the character contragrediently.
The multiplication by `k` permutes the sheets. -/
theorem deckNorm_move (k : G) (y : V ⟶ K.X) (χ ψ : M)
    (hχ : ∀ n, R.toPerfPair χ (ρ k n) = R.toPerfPair ψ n) :
    E.deckNorm σ (V := V) (l := l ≫ (σ k).asIso.hom.left)
      (by rw [Category.assoc, show (σ k).asIso.hom.left ≫ p = p from Over.w _, hl])
      D b R ρ y (Multiplicative.ofAdd χ) = E.deckNorm σ hl D b R ρ y (Multiplicative.ofAdd ψ) := by
  rw [deckNorm_apply, deckNorm_apply]
  symm
  apply Fintype.prod_equiv (Equiv.mulLeft k)
  intro g
  have hs : deckSheet σ (V := V) (l := l ≫ (σ k).asIso.hom.left)
      (by rw [Category.assoc, show (σ k).asIso.hom.left ≫ p = p from Over.w _, hl]) (k * g) =
        deckSheet σ hl g := by
    apply pullback.hom_ext
    · rw [deckSheet_fst, deckSheet_fst]
    · rw [deckSheet_snd, deckSheet_snd, Category.assoc]
      have he : (σ k).asIso.hom.left ≫ (σ (k * g)⁻¹).asIso.hom.left = (σ g⁻¹).asIso.hom.left := by
        change (underlyingAction σ k).asIso.hom ≫ (underlyingAction σ (k * g)⁻¹).asIso.hom =
          (underlyingAction σ g⁻¹).asIso.hom
        rw [← Iso.trans_hom, ← Aut.mul_asIso, ← map_mul, mul_inv_rev, mul_assoc, inv_mul_cancel,
          mul_one]
      rw [he]
  simp only [Equiv.coe_mulLeft, hs, map_mul, Module.End.mul_apply, hχ]

end UnitRestriction
end Langlands.Ngo.Hitchin
