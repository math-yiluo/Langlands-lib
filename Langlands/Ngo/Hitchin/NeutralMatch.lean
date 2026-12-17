import Langlands.Ngo.Hitchin.NeutralCut
import Langlands.Ngo.Hitchin.NeutralCovers
import Langlands.GroupScheme.OpenSubtorsor

/-! # Comparing a reduction with a prescribed choice of components -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.RelativeIdentityComponent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.Neutral

section Compare
variable {B D X L : Scheme.{u}} {G : GroupScheme B} {U : Set G.X.left}
  {Q : FppfTorsor G} {V : Type u} [Finite V] {A : V → (D ⟶ B)}
  {J K : GroupScheme X} {i : J ⟶ K} {R P : FppfTorsor J} {T : FppfTorsor K}

private lemma translate (f : Along i R T) (g : Along i P T) [IsOpenImmersion g.hom.left]
    (r : L ⟶ R.X.left) (h : Set.range (r ≫ f.hom.left) ⊆ Set.range g.hom.left)
    {Z : Scheme.{u}} (z : Z ⟶ R.X.left) (l : Z ⟶ L) (hz : z ≫ R.X.hom = l ≫ r ≫ R.X.hom) :
    Set.range (z ≫ f.hom.left) ⊆ Set.range g.hom.left := by
  let y := IsOpenImmersion.lift _ _ h
  have hy : y ≫ g.hom.left = r ≫ f.hom.left := IsOpenImmersion.lift_fac _ _ h
  have he : y ≫ P.X.hom = r ≫ R.X.hom := by
    rw [← Over.w g.hom, ← Category.assoc, hy, Category.assoc, Over.w]
  let W := Over.mk (z ≫ R.X.hom)
  let p : W ⟶ P.X := Over.homMk (l ≫ y) (by rw [Category.assoc, he, ← hz]; rfl)
  let x : W ⟶ R.X := Over.homMk (l ≫ r) (by rw [Category.assoc, ← hz]; rfl)
  let z' : W ⟶ R.X := Over.homMk z rfl
  have hp : p ≫ g.hom = x ≫ f.hom := by
    apply Over.OverMorphism.ext
    change (l ≫ y) ≫ g.hom.left = (l ≫ r) ≫ f.hom.left
    rw [Category.assoc, hy, Category.assoc]
  obtain ⟨j, hj, -⟩ := R.simplyTransitive x z'
  have e : (j • p) ≫ g.hom = z' ≫ f.hom := by
    rw [g.equivariant, hp, ← f.equivariant, hj]
  have ee : (j • p).left ≫ g.hom.left = z ≫ f.hom.left := congrArg CommaMorphism.left e
  rw [← ee]
  rintro _ ⟨w, rfl⟩
  exact ⟨_, rfl⟩

/-- For maps to a common torsor it suffices to match one chosen point above
 each of the exceptional fibres. -/
private theorem compareCuts [IsOpenImmersion i.hom.hom.left]
    (C : ∀ v, Cut Q (A v) U) (h : Pairwise (fun v w => Disjoint (Set.range (A v)) (Set.range (A w))))
    (f : Along i R T) (g : Along i P T) [IsOpenImmersion g.hom.left]
    (q : T.X.left ⟶ Q.X.left) (b : X ⟶ B) (π : B ⟶ X) (w : q ≫ Q.X.hom = T.X.hom ≫ b)
    (hb : b ≫ π = 𝟙 _) (hg : Set.range g.hom.left = q ⁻¹' (Cut.inter C : Set Q.X.left))
    (r : V → (L ⟶ R.X.left)) (t : L ⟶ D) (c : D ⟶ L)
    (hr : ∀ v, r v ≫ R.X.hom ≫ b = t ≫ A v)
    (hc : ∀ v, A v ≫ π = c ≫ r v ≫ R.X.hom)
    (hm : ∀ v, Set.range (r v ≫ f.hom.left ≫ q) ⊆ (C v).W) : Nonempty (P ≅ R) := by
  have hit (v : V) : Set.range (r v ≫ f.hom.left) ⊆ Set.range g.hom.left := by
    rw [hg]
    rintro _ ⟨z, rfl⟩
    refine (Cut.mem_inter C _).mpr fun u => ?_
    by_cases e : v = u
    · subst u; exact hm v ⟨z, rfl⟩
    apply (C u).off
    apply Set.disjoint_left.mp (h e)
    have hf : (r v ≫ f.hom.left) ≫ q ≫ Q.X.hom = t ≫ A v := by
      rw [w, Category.assoc, ← Category.assoc f.hom.left, Over.w, hr]
    exact ⟨t z, congrArg (fun (k : L ⟶ B) => k z) hf.symm⟩
  suffices hs : Set.range f.hom.left ⊆ Set.range g.hom.left by
    obtain ⟨e, -⟩ := f.exists_hom_of_range_subset g hs
    exact ⟨(asIso e).symm⟩
  rw [hg, Set.range_subset_iff]
  suffices hs : Set.range (f.hom.left ≫ q) ⊆ Cut.inter C from fun z => hs ⟨z, rfl⟩
  apply Cut.range_inter C
  intro v Z z u hz
  have he : z ≫ R.X.hom = (u ≫ c) ≫ r v ≫ R.X.hom := by
    rw [Category.assoc, w, ← Category.assoc f.hom.left, Over.w] at hz
    rw [Category.assoc, ← hc, ← Category.assoc, ← hz, Category.assoc, Category.assoc, hb,
      Category.comp_id]
  have hh := translate f g (r v) (hit v) z (u ≫ c) he
  rw [hg] at hh
  rintro _ ⟨y, rfl⟩
  exact (Cut.mem_inter C _).mp (hh ⟨y, rfl⟩) v

end Compare

section Reindex
variable {X D : Scheme.{u}} {H G : GroupScheme X} {Y Z : Over X}

private theorem alongReindex {J : GroupScheme X} (i : J ⟶ G) (R : FppfTorsor J)
    (Q : Fiber G Z) (b : Y ⟶ Z) (t : Over.mk (𝟙 X) ⟶ Y) (s : Over.mk (𝟙 X) ⟶ Z)
    (e : t ≫ b = s) (f : Along i R (((reindex G s).obj Q).changeGroup (baseChangeIdIso G))) :
    ∃ g : Along i R (((reindex G t).obj ((reindex G b).obj Q)).changeGroup (baseChangeIdIso G)),
      g.hom.left ≫ FppfTorsor.projection G t ((reindex G b).obj Q) ≫ FppfTorsor.projection G b Q =
        f.hom.left ≫ FppfTorsor.projection G s Q := by
  subst s
  let a := (reindexCompHom G t b Q).changeGroup (baseChangeIdIso G)
  refine ⟨⟨f.hom ≫ a.symm.iso.hom, ?_⟩, ?_⟩
  · intro W j r
    rw [← Category.assoc, f.equivariant, a.symm.equivariant, Category.assoc]
  · have he : a.iso.hom.left ≫ FppfTorsor.projection G (t ≫ b) Q =
        FppfTorsor.projection G t ((reindex G b).obj Q) ≫ FppfTorsor.projection G b Q := reindexComp_projection G t b Q
    change (f.hom.left ≫ a.iso.inv.left) ≫ _ = _
    rw [← he, Category.assoc, ← Category.assoc a.iso.inv.left]
    have hi : a.iso.inv.left ≫ a.iso.hom.left = 𝟙 _ := congrArg CommaMorphism.left a.iso.inv_hom_id
    rw [hi, Category.id_comp]

private lemma inv_comm {C : Type*} [Category* C] {A B A' B' : C}
    (e : A ≅ A') (f : B ≅ B') {g : A ⟶ B} {g' : A' ⟶ B'}
    (h : g ≫ f.hom = e.hom ≫ g') : e.inv ≫ g = g' ≫ f.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

private lemma range_comm {A B A' B' : GroupScheme X}
    (e : A ≅ A') (f : B ≅ B') {g : A ⟶ B} {g' : A' ⟶ B'}
    (h : g ≫ f.hom = e.hom ≫ g') (y : B.X.left)
    (hy : f.hom.hom.hom.left y ∈ Set.range g'.hom.hom.left) : y ∈ Set.range g.hom.hom.left := by
  obtain ⟨x, hx⟩ := hy
  have he : e.inv.hom.hom.left ≫ g.hom.hom.left = g'.hom.hom.left ≫ f.inv.hom.hom.left :=
    congrArg (fun (j : A' ⟶ B) => j.hom.hom.left) (inv_comm e f h)
  have hf : f.hom.hom.hom.left ≫ f.inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun (j : B ⟶ B) => j.hom.hom.left) f.hom_inv_id
  exact ⟨e.inv.hom.hom.left x, (congrArg (fun (j : A'.X.left ⟶ B.X.left) => j x) he).trans
    ((congrArg f.inv.hom.hom.left hx).trans (congrArg (fun (j : B.X.left ⟶ B.X.left) => j y) hf))⟩

/-- Impose the cuts on the pullback and transport the group along the
composition isomorphism of base change. -/
theorem cutsAlong (i : H ⟶ G) [IsOpenImmersion i.hom.hom.left] (Q : Fiber G Z)
    (b : Y ⟶ Z) {V : Type u} [Finite V] {A : V → (D ⟶ Y.left)}
    (C : ∀ v, Cut (Q.pullback b.left) (A v) (pullback.fst ((baseChange Z.hom).obj G).X.hom b.left ⁻¹'
      Set.range ((baseChange Z.hom).map i).hom.hom.left))
    (hd : Pairwise (fun v w => Disjoint (Set.range (A v)) (Set.range (A w))))
    (ho : ∀ y : ((baseChange Y.hom).obj G).X.left,
      (∀ v, ((baseChange Y.hom).obj G).X.hom y ∉ Set.range (A v)) →
        y ∈ Set.range ((baseChange Y.hom).map i).hom.hom.left) :
    ∃ P : Fiber H Y, ∃ g : Along ((baseChange Y.hom).map i) P ((reindex G b).obj Q),
      IsOpenImmersion g.hom.left ∧ Set.range g.hom.left = (Cut.inter C : Set (Q.pullback b.left).X.left) := by
  let j := (baseChange Z.hom).map i
  let j' := (baseChange b.left).map j
  have h := Descent.pullbackComparison_naturality Z.hom b.left Y.hom (Over.w b) i
  have : IsOpenImmersion j.hom.hom.left := MorphismProperty.of_isPullback
    (overPullback_isPullback Z.hom i.hom.hom).flip inferInstance
  have : IsOpenImmersion j'.hom.hom.left := MorphismProperty.of_isPullback
    (overPullback_isPullback b.left j.hom.hom).flip inferInstance
  have hr : Set.range j'.hom.hom.left = pullback.fst ((baseChange Z.hom).obj G).X.hom b.left ⁻¹'
      Set.range j.hom.hom.left := range_of_isPullback (overPullback_isPullback b.left j.hom.hom)
  have hh (y : ((baseChange b.left).obj ((baseChange Z.hom).obj G)).X.left)
      (hy : ∀ v, ((baseChange b.left).obj ((baseChange Z.hom).obj G)).X.hom y ∉ Set.range (A v)) :
      y ∈ Set.range j'.hom.hom.left := by
    apply range_comm (groupComparison H b) (groupComparison G b) h
    apply ho
    have hw := Over.w (groupComparison G b).hom.hom.hom
    rw [← hw] at hy
    exact hy
  obtain ⟨P, g, hi, hg⟩ := exists_openSubtorsor (Q.pullback b.left) (Cut.inter C) j' (by
    intro T x l hx
    rw [hr]
    apply Cut.test C _ x l hx
    intro y hy
    rw [← hr]
    exact hh y hy) (Cut.surj C hd)
  exact ⟨P.changeGroup (groupComparison H b), g.changeGroup (groupComparison H b)
    (groupComparison G b) ((baseChange Y.hom).map i) (inv_comm _ _ h), hi, hg⟩

end Reindex

section Specialize

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {J K : CommGroupScheme X.left}
  {i : J ⟶ K} {S D : Over (Spec (.of k))} {Q : Bun X K.toGrp S}
  {V : Type u} [Finite V] {A : V → (S.left ⟶ (family X S).left)}
  {U : Set (familyGroup X K.toGrp S).X.left}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- A family of reductions obtained by fixing the specified labels over `D`. -/
structure Lift (i : J ⟶ K) (M : ∀ v, Mark Q (A v) U) (p : D ⟶ S)
    (A' : V → (D.left ⟶ (family X D).left)) (d : ∀ v, D.left ⟶ (M v).E.left) where
  C : ∀ v, Cut (Q.pullback ((Over.pullback X.hom).map p).left) (A' v)
    (pullback.fst (familyGroup X K.toGrp S).X.hom ((Over.pullback X.hom).map p).left ⁻¹' U)
  matches_lab : ∀ v, (M v).Matches ((Over.pullback X.hom).map p).left (A' v) p.left (d v) (C v).W
  P : Bun X J.toGrp D
  g : Along ((baseChange (family X D).hom).map (CommGroupScheme.groupHom i)) P
    ((Bun.restrict X K.toGrp p).obj Q)
  op : IsOpenImmersion g.hom.left
  image : Set.range g.hom.left =
    (Cut.inter C : Set (Q.pullback ((Over.pullback X.hom).map p).left).X.left)

/-- The image of a rational point of a reduction in the original marked fibre. -/
theorem markedPoint [IsAlgClosed k] {s : pt ⟶ S} {R : FppfTorsor J.toGrp}
    (f : Along (CommGroupScheme.groupHom i) R ((picardFiber X K s).obj Q))
    (l : Spec (.of k) ⟶ X.left) (a : S.left ⟶ (family X S).left)
    (h : s.left ≫ a = l ≫ (parameterFiber X s).left) :
    ∃ (r : Spec (.of k) ⟶ R.X.left) (y : Spec (.of k) ⟶ (Q.pullback a).X.left),
      r ≫ R.X.hom = l ∧ y ≫ (Q.pullback a).X.hom = s.left ∧
      y ≫ pullback.fst Q.X.hom a = r ≫ f.hom.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q := by
  let Z : Over (Spec (.of k)) := Over.mk (pullback.snd R.X.hom l)
  have : LocallyOfFiniteType Z.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd R.X.hom l))
  obtain ⟨x, _⟩ := (pullback.snd R.X.hom l).surjective (IsLocalRing.closedPoint k)
  let z := Langlands.AlgebraicGeometry.ComponentConstant.representative Z (.mk x)
  let r := z.left ≫ pullback.fst R.X.hom l
  have hr : r ≫ R.X.hom = l := by
    have hz : z.left ≫ pullback.snd R.X.hom l = 𝟙 _ := Over.w z
    unfold r
    rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.id_comp]
  let q := FppfTorsor.projection K.toGrp (parameterFiber X s) Q
  have hw : q ≫ Q.X.hom = ((picardFiber X K s).obj Q).X.hom ≫ (parameterFiber X s).left :=
    pullback.condition
  have e : (r ≫ f.hom.left ≫ q) ≫ Q.X.hom = s.left ≫ a := by
    rw [Category.assoc r, Category.assoc f.hom.left, hw, ← Category.assoc f.hom.left, Over.w,
      ← Category.assoc, hr, h]
  exact ⟨r, pullback.lift _ _ e, hr, pullback.lift_snd .., pullback.lift_fst ..⟩

/-- The lift realizes every rational reduction with the prescribed labels. -/
theorem Lift.specialize [IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left]
    {M : ∀ v, Mark Q (A v) U} {p : D ⟶ S} {A' : V → (D.left ⟶ (family X D).left)}
    {d : ∀ v, D.left ⟶ (M v).E.left} (L : Lift i M p A' d)
    (hd : Pairwise (fun v w => Disjoint (Set.range (A' v)) (Set.range (A' w))))
    {s : pt ⟶ S} {R : FppfTorsor J.toGrp}
    (f : Along (CommGroupScheme.groupHom i) R ((picardFiber X K s).obj Q))
    (t : pt ⟶ D) (ht : t ≫ p = s) (r : V → (Spec (.of k) ⟶ R.X.left))
    (y : ∀ v, Spec (.of k) ⟶ (Q.pullback (A v)).X.left)
    (hr : ∀ v, r v ≫ R.X.hom ≫ (parameterFiber X t).left = t.left ≫ A' v)
    (ha : ∀ v, A' v ≫ (family X D).hom = D.hom ≫ r v ≫ R.X.hom)
    (hy : ∀ v, y v ≫ (Q.pullback (A v)).X.hom = s.left)
    (he : ∀ v, y v ≫ pullback.fst Q.X.hom (A v) =
      r v ≫ f.hom.left ≫ FppfTorsor.projection K.toGrp (parameterFiber X s) Q)
    (hm : ∀ v, y v ≫ (M v).lab.left = t.left ≫ d v) :
    Nonempty ((picardFiber X J t).obj L.P ≅ R) := by
  let b := (Over.pullback X.hom).map p
  have eb : parameterFiber X t ≫ b = parameterFiber X s := by
    rw [← ht, ← parameterFiber_comp X t, ← parameterFiber_comp X (t ≫ p),
      Category.assoc, Functor.map_comp]
  obtain ⟨f', hf'⟩ := alongReindex (CommGroupScheme.groupHom i) R Q b (parameterFiber X t)
    (parameterFiber X s) eb f
  let T := (picardFiber X K t).obj ((Bun.restrict X K.toGrp p).obj Q)
  let g := picardFiberAlong X i t L.g
  let q := FppfTorsor.projection K.toGrp (parameterFiber X t) ((Bun.restrict X K.toGrp p).obj Q)
  let Q' := Q.pullback b.left
  have w : q ≫ Q'.X.hom = T.X.hom ≫ (parameterFiber X t).left := pullback.condition
  have hp := overPullback_isPullback (parameterFiber X t).left L.g.hom
  have : IsOpenImmersion g.hom.left := MorphismProperty.of_isPullback hp.flip L.op
  have hg : Set.range g.hom.left = q ⁻¹' Set.range L.g.hom.left := range_of_isPullback hp
  rw [L.image] at hg
  refine compareCuts L.C hd f' g q (parameterFiber X t).left (family X D).hom w
    (Over.w (parameterFiber X t)) hg r t.left D.hom hr ha ?_
  intro v
  apply ((L.matches_lab v) _ t.left (y v) ?_ ?_ ?_).mpr (hm v)
  · rw [Category.assoc, Category.assoc, w, ← Category.assoc f'.hom.left, show f'.hom.left ≫ T.X.hom = R.X.hom from Over.w f'.hom, hr]
  · exact (hy v).trans (congrArg CommaMorphism.left ht).symm
  · rw [he, ← hf']
    rw [Category.assoc, Category.assoc]
    rfl

end Specialize

end Langlands.Ngo.Hitchin.Neutral
