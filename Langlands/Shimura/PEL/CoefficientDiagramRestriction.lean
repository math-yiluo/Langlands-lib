import Mathlib.CategoryTheory.Whiskering

/-! # Restriction maps on diagrams of coefficients -/

namespace Langlands.Shimura.PEL.CoefficientDiagramRestriction

open CategoryTheory

variable {I A A' A'' B B' B'' C C' C'' D : Type*}
  [Category* I] [Category* A] [Category* A'] [Category* A'']
  [Category* B] [Category* B'] [Category* B'']
  [Category* C] [Category* C'] [Category* C''] [Category* D]
  (F : A ⥤ B) (L : B ⥤ C) (G : C ⥤ D)
  (F' : A' ⥤ B') (L' : B' ⥤ C') (G' : C' ⥤ D)
  (F'' : A'' ⥤ B'') (L'' : B'' ⥤ C'') (G'' : C'' ⥤ D)

/-- Apply the restriction of the output functor, compare the restrictions of
coefficients, and finally apply the given map of diagrams. -/
def map {s : A ⥤ A'} {t : C ⥤ C'} (δ : G ⟶ t ⋙ G')
    (r : (F ⋙ L) ⋙ t ⟶ s ⋙ F' ⋙ L') {M : I ⥤ A} {N : I ⥤ A'} (α : M ⋙ s ⟶ N) :
    (M ⋙ F ⋙ L ⋙ G) ⟶ (N ⋙ F' ⋙ L' ⋙ G') :=
  Functor.whiskerLeft (M ⋙ F ⋙ L) δ ≫
    Functor.whiskerRight (Functor.whiskerLeft M r ≫ Functor.whiskerRight α (F' ⋙ L')) G'

/-- The diagram map preserves identities if the coefficient comparison and the
restriction of the output functor both respect the identity. -/
theorem map_id {s : A ⥤ A} {t : C ⥤ C} (δ : G ⟶ t ⋙ G)
    (r : (F ⋙ L) ⋙ t ⟶ s ⋙ F ⋙ L) (u : s ⟶ 𝟭 A) (v : t ⟶ 𝟭 C)
    (hδ : δ ≫ Functor.whiskerRight v G = 𝟙 G)
    (hr : ∀ P, r.app P ≫ (F ⋙ L).map (u.app P) = v.app ((F ⋙ L).obj P))
    (M : I ⥤ A) :
    map F L G F L G δ r (N := M) (Functor.whiskerLeft M u) = 𝟙 _ := by
  apply NatTrans.ext
  funext i
  let Q := (F ⋙ L).obj (M.obj i)
  exact (congrArg (fun a => δ.app Q ≫ G.map a) (hr (M.obj i))).trans
    (congrArg (fun a => NatTrans.app a Q) hδ)

/-- Two diagram maps compose if both restriction comparisons respect
composition and the diagram maps compose over the given comparison. -/
theorem map_comp {s : A ⥤ A'} {s' : A' ⥤ A''} {s₀ : A ⥤ A''}
    {t : C ⥤ C'} {t' : C' ⥤ C''} {t₀ : C ⥤ C''}
    (δ : G ⟶ t ⋙ G') (δ' : G' ⟶ t' ⋙ G'') (δ₀ : G ⟶ t₀ ⋙ G'')
    (r : (F ⋙ L) ⋙ t ⟶ s ⋙ F' ⋙ L') (r' : (F' ⋙ L') ⋙ t' ⟶ s' ⋙ F'' ⋙ L'')
    (r₀ : (F ⋙ L) ⋙ t₀ ⟶ s₀ ⋙ F'' ⋙ L'') (u : s ⋙ s' ⟶ s₀) (v : t ⋙ t' ⟶ t₀)
    (hδ : δ ≫ Functor.whiskerLeft t δ' ≫ Functor.whiskerRight v G'' = δ₀)
    (hr : ∀ P, (t'.map (r.app P) ≫ r'.app (s.obj P)) ≫ (F'' ⋙ L'').map (u.app P) =
      v.app ((F ⋙ L).obj P) ≫ r₀.app P)
    {M : I ⥤ A} {N : I ⥤ A'} {O : I ⥤ A''}
    (α : M ⋙ s ⟶ N) (β : N ⋙ s' ⟶ O) (γ : M ⋙ s₀ ⟶ O)
    (hγ : Functor.whiskerLeft M u ≫ γ = Functor.whiskerRight α s' ≫ β) :
    map F L G F' L' G' δ r α ≫ map F' L' G' F'' L'' G'' δ' r' β =
      map F L G F'' L'' G'' δ₀ r₀ γ := by
  apply NatTrans.ext
  funext i
  let P := M.obj i
  let Q := (F ⋙ L).obj P
  let a := r.app P ≫ (F' ⋙ L').map (α.app i)
  let b := r'.app (N.obj i) ≫ (F'' ⋙ L'').map (β.app i)
  let c := r₀.app P ≫ (F'' ⋙ L'').map (γ.app i)
  have hn : t'.map ((F' ⋙ L').map (α.app i)) ≫ r'.app (N.obj i) =
      r'.app (s.obj P) ≫ (F'' ⋙ L'').map (s'.map (α.app i)) := r'.naturality (α.app i)
  have hi : s'.map (α.app i) ≫ β.app i = u.app P ≫ γ.app i :=
    congrArg (fun z => NatTrans.app z i) hγ.symm
  have h : t'.map a ≫ b = v.app Q ≫ c := by
    dsimp only [a, b, c]
    rw [t'.map_comp, Category.assoc, ← Category.assoc (t'.map ((F' ⋙ L').map (α.app i))), hn,
      Category.assoc, ← (F'' ⋙ L'').map_comp, hi, (F'' ⋙ L'').map_comp]
    calc
      _ = ((t'.map (r.app P) ≫ r'.app (s.obj P)) ≫ (F'' ⋙ L'').map (u.app P)) ≫
          (F'' ⋙ L'').map (γ.app i) := by simp only [Category.assoc]
      _ = _ := by rw [hr P, Category.assoc]
  have hn' : G'.map a ≫ δ'.app ((F' ⋙ L').obj (N.obj i)) =
      δ'.app (t.obj Q) ≫ G''.map (t'.map a) := δ'.naturality a
  have hQ : δ.app Q ≫ δ'.app (t.obj Q) ≫ G''.map (v.app Q) = δ₀.app Q :=
    congrArg (fun z => NatTrans.app z Q) hδ
  change (δ.app Q ≫ G'.map a) ≫ (δ'.app _ ≫ G''.map b) = δ₀.app Q ≫ G''.map c
  rw [Category.assoc, ← Category.assoc (G'.map a), hn', Category.assoc,
    ← G''.map_comp, h, G''.map_comp, ← Category.assoc (δ'.app (t.obj Q)),
    ← Category.assoc, hQ]

end Langlands.Shimura.PEL.CoefficientDiagramRestriction
