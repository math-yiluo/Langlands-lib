import Langlands.Ngo.Hitchin.NeutralFibres
import Langlands.Ngo.Hitchin.NeutralMatch

/-! # Reductions to the neutral subgroup on finite étale parameter covers -/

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

namespace Langlands.Ngo.Hitchin

open Neutral

variable {k : Type u} [Field k]

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

private theorem coversOfMarks [IsAlgClosed k] {X : Over (Spec (.of k))}
    {J K : CommGroupScheme X.left} (i : J ⟶ K)
    [IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left]
    {S : Over (Spec (.of k))} (Q : Bun X K.toGrp S) {V : Type u} [Finite V]
    (l : V → (Spec (.of k) ⟶ X.left))
    (A : ∀ D : Over (Spec (.of k)), V → (D.left ⟶ (family X D).left))
    (hc : ∀ D v, IsClosedImmersion (A D v))
    (hd : ∀ D, Pairwise (fun v w => Disjoint (Set.range (A D v)) (Set.range (A D w))))
    (hp : ∀ D v, A D v ≫ (family X D).hom = D.hom ≫ l v)
    (hn : ∀ {D} (p : D ⟶ S) v, p.left ≫ A S v = A D v ≫ ((Over.pullback X.hom).map p).left)
    (hs : ∀ {D} (s : pt ⟶ D) v, s.left ≫ A D v = l v ≫ (parameterFiber X s).left)
    (ho : ∀ D (y : (familyGroup X K.toGrp D).X.left),
      (∀ v, (familyGroup X K.toGrp D).X.hom y ∉ Set.range (A D v)) →
        y ∈ Set.range ((baseChange (family X D).hom).map (CommGroupScheme.groupHom i)).hom.hom.left)
    (M : ∀ v, Mark Q (A S v)
      (Set.range ((baseChange (family X S).hom).map (CommGroupScheme.groupHom i)).hom.hom.left)) :
    Nonempty (ReductionCovers X i Q) := by
  obtain ⟨F⟩ := choices (fun v => (M v).E) (fun v => (M v).fin) (fun v => (M v).et)
    (fun v => (M v).sur)
  let D : F.J → Over (Spec (.of k)) := fun j => Over.mk ((F.D j).hom ≫ S.hom)
  let p (j : F.J) : D j ⟶ S := Over.homMk (F.D j).hom rfl
  have build (j : F.J) : Nonempty (Lift i M (p j) (A (D j)) (fun v => (F.d j v).left)) := by
    let b := (Over.pullback X.hom).map (p j)
    choose C hC using fun v => (M v).cut b.left (A (D j) v) (p j).left (F.d j v).left
      (hn (p j) v).symm (Over.w (F.d j v))
    obtain ⟨P, g, op, image⟩ := cutsAlong (CommGroupScheme.groupHom i) Q b C (hd (D j)) (ho (D j))
    exact ⟨C, hC, P, g, op, image⟩
  let L := fun j => Classical.choice (build j)
  refine ⟨F.J, F.fin, F.ne, D, p, F.finite, F.etale, F.sur, F.conn,
    fun j => (L j).P, fun j => (L j).g, ?_⟩
  intro s R f
  choose r y hr hy he using fun v => markedPoint f (l v) (A S v) (hs s v)
  let T := Over.mk s.left
  let e (v : V) : T ⟶ (M v).E := Over.homMk (y v ≫ (M v).lab.left) (by
    rw [Category.assoc, Over.w, hy]; rfl)
  have : Subsingleton T.left := inferInstanceAs (Subsingleton (Spec (.of k)))
  have : Nonempty T.left := ⟨IsLocalRing.closedPoint k⟩
  obtain ⟨j, t, ht⟩ := F.all T e
  let u : pt ⟶ D j := Over.homMk t.left (by
    change t.left ≫ (F.D j).hom ≫ S.hom = _
    rw [← Category.assoc, Over.w]
    exact Over.w s)
  have hu : u ≫ p j = s := Over.OverMorphism.ext (Over.w t)
  refine ⟨j, u, hu, (L j).specialize (hd (D j)) f u hu r y ?_ ?_ hy he ?_⟩
  · intro v
    rw [← Category.assoc, hr, hs]
  · intro v
    rw [hr, hp]
  · exact fun v => (congrArg CommaMorphism.left (ht v)).symm

/-- Finite étale parameter covers carrying reductions to the neutral subgroup,
with all rational reductions realized up to isomorphism. -/
theorem neutralReductionStatement : NeutralReductionStatement.{u} := by
  intro k _ _ X _ _ _ J K _ _ i h S Q
  have : IsOpenImmersion (CommGroupScheme.groupHom i).hom.hom.left := h.neutral.isOpenImmersion
  have : Finite (exceptionalSet i) := finite_exceptionalSet h
  exact coversOfMarks i Q (rationalPoint h) (fun D v => fibreSection h v D)
    (fun _ _ => inferInstance) (pairwise_disjoint_range_fibreSection h)
    (fun D v => fibreSection_snd h v D) (fun p v => fibreSection_naturality h v S p)
    (fun s v => fibreSection_parameter h v _ s) (mem_range_of_forall_not_mem h)
    (fun v => Classical.choice (mark_nonempty h v S Q))

end Langlands.Ngo.Hitchin
